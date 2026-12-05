module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Generalized CUR decomposition for matrix pairs", arXiv:2107.03126,
   https://arxiv.org/abs/2107.03126, DOI: https://doi.org/10.1137/21m1432119. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.VanLoanGsvd
public import PaperLib.NumericalAnalysis.LinearAlgebra.DeimCur

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# SVD Error Bounds, Subspace-Angle Examples, and Trace-Ratio Maximization

Formalization of Section 4.2 (SVD error bounds, Proposition 4.3, and Example 4.4), Section 1
Example 1.1 (colored-noise rank-2 setup), and the Section 5 Experiment 5.3 (``)
trace-ratio maximization problem from Perfect Y. Gidisu and Michiel E. Hochstenbach,
*A Generalized CUR decomposition for matrix pairs* (`gcur.tex`,
`arXiv:2107.03126`), inside `namespace Papers.arxiv_2107_03126`.

## Main declarations

* **Section 4.2 SVD block partition and Proposition 4.3 error bounds**:
  `Papers.arxiv_2107_03126.gcur_sec42_svd_partition`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_lower_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_subspace_angle_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_vector_angle_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_proposition`,
  `Papers.arxiv_2107_03126.gcur_sec42_eq_singularValue_of_range_eq`.
* **Section 4.2 Example 4.4 large-angle witness**:
  `Papers.arxiv_2107_03126.gcur_sec42_example_large_sin`.
* **Section 1 Example 1.1 and Section 5 Experiment 5.3 (``) trace-ratio
  maximization**:
  `Papers.arxiv_2107_03126.gcur_intro_example1_colored_noise`,
  `Papers.arxiv_2107_03126.gcurTraceRatioObj`,
  `Papers.arxiv_2107_03126.gcurTraceRatioObj_def`,
  `Papers.arxiv_2107_03126.gcurTraceRatioObj_zero_left`,
  `Papers.arxiv_2107_03126.gcurTraceRatioObj_zero_mid`,
  `Papers.arxiv_2107_03126.gcurTraceRatioObj_zero_right`,
  `Papers.arxiv_2107_03126.gcur_exp3_trace_ratio_max`.

## Source correspondence

Corresponds to `gcur.tex` (`arXiv:2107.03126`):

* Section ``, Example 1.1 (lines 208–223):
  `Papers.arxiv_2107_03126.gcur_intro_example1_colored_noise`.
* Section 4.2, Proposition 4.3 (lines 442–477):
  `Papers.arxiv_2107_03126.gcur_sec42_svd_partition`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_lower_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_subspace_angle_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_svd_vector_angle_bound`,
  `Papers.arxiv_2107_03126.gcur_sec42_proposition`,
  `Papers.arxiv_2107_03126.gcur_sec42_eq_singularValue_of_range_eq`.
* Section 4.2, Example 4.4 (lines 478–483):
  `Papers.arxiv_2107_03126.gcur_sec42_example_large_sin`.
* Section 5, Experiment 5.3 (``, lines 681–685):
  `Papers.arxiv_2107_03126.gcurTraceRatioObj`,
  `Papers.arxiv_2107_03126.gcur_exp3_trace_ratio_max`.

## Formalization Notes

* **`gcur.tex:464, 472` (Proposition 4.3 proof additivity)**: the proof writes `=` instead of `≤`
  when splitting `‖A(I - Q_k Q_kᵀ)‖²` across the orthogonal ranges `W_k` and `W_perp`.
  `Papers.arxiv_2107_03126.gcur_sec42_svd_partition` formalizes the repaired `≤` inequality
  derived from Pythagoras on vectors in the orthogonal ranges `W_k` and `W_perp`.
* **`gcur.tex:476` (singular-value index shift)**: the prose states that `‖A(I - Q_k Q_kᵀ)‖`
  is close to `ψ_k(A)` when `range Q_k` approximates `range Z_k`; the exact value when
  `range Q_k = range Z_k` is the `(k + 1)`-st singular value `ψ_{k+1}(A)` (`A.singularValue k` in
  0-based indexing), as proved in
  `Papers.arxiv_2107_03126.gcur_sec42_eq_singularValue_of_range_eq`.
* **`gcur.tex:682–684` (Experiment 5.3, ``, trace-ratio maximizer)**: the maximization
  problem constrains `Uᵀ U = I_k`, whereas the leading `k` right eigenvectors of
  `(Bᵀ B)⁻¹ (Aᵀ A)` are the columns of `D.X = (D.Yᵀ)⁻¹` (rather than the transpose of `D.Y` from
  `\eqref{eqn:matrix_Y}`), which need not be orthonormal. By basis invariance under invertible
  right multiplication, any orthonormal basis `U_hat` of `range (leadingCols hk D.X).mulVecLin`
  satisfies `U_hatᵀ * U_hat = 1` and attains the exact global maximum
  (`Papers.arxiv_2107_03126.gcur_exp3_trace_ratio_max`).
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix
open scoped InnerProductSpace

/-! ### Private Helpers -/

section Helpers

private lemma prefixCols_eq_deimPrefixMatrix {p n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin p) (Fin n) ℝ) : leadingCols hk M = deimPrefixMatrix M k hk := by
  ext i j
  rw [leadingCols_apply, deimPrefixMatrix_apply]

private lemma prefixCols_transpose_mul_tailCols {p n k : ℕ} (hk : k ≤ n)
    {Q : Matrix (Fin p) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    (leadingCols hk Q)ᵀ * tailCols hk Q = 0 := by
  ext i j
  have hQgram := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (Fin.castLE hk i))
    ⟨k + j.1, by omega⟩
  have hne : Fin.castLE hk i ≠ ⟨k + j.1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [Matrix.one_apply_ne hne] at hQgram
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, leadingCols_apply, tailCols_apply,
    Matrix.zero_apply] using hQgram

private lemma matrix_mul_diagonal_mul_transpose_split {p q n k : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin p) (Fin n) ℝ) (w : Fin n → ℝ) (Q : Matrix (Fin q) (Fin n) ℝ) :
    P * Matrix.diagonal w * Qᵀ =
      leadingCols hk P * Matrix.diagonal (fun l : Fin k ↦ w (Fin.castLE hk l)) *
        (leadingCols hk Q)ᵀ +
      tailCols hk P * Matrix.diagonal (fun l : Fin (n - k) ↦ w ⟨k + l.1, by omega⟩) *
        (tailCols hk Q)ᵀ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, leadingCols_apply, tailCols_apply]
  rw [← Equiv.sum_comp e (fun l ↦ P i l * w l * Q j l), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [show e (Sum.inl l) = Fin.castLE hk l from Fin.ext rfl]
  · rw [show e (Sum.inr l) = ⟨k + l.1, by omega⟩ from Fin.ext rfl]

private lemma spectralNorm_sq_le_of_forall {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    spectralNorm M ^ 2 ≤ c := by
  have hle : spectralNorm M ≤ Real.sqrt c :=
    (spectralNorm_le_iff (Real.sqrt_nonneg c)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp <| by
        rw [mul_pow, Real.sq_sqrt hc]
        exact h x
  exact (pow_le_pow_left₀ (spectralNorm_nonneg M) hle 2).trans_eq (Real.sq_sqrt hc)

private lemma prefix_eye_transpose_mul_diag_mul {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    {E : Matrix (Fin n) (Fin k) ℝ}
    (hE : E = Matrix.of fun i j ↦ if i = Fin.castLE hk j then (1 : ℝ) else 0) :
    Eᵀ * Matrix.diagonal w * E = Matrix.diagonal (fun j : Fin k ↦ w (Fin.castLE hk j)) := by
  rw [hE]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.castLE hk a)]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.castLE hk a ≠ Fin.castLE hk b := fun h ↦ hab (Fin.castLE_injective hk h)
      simp [hab, hne]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma norm_toEuclideanLin_sq_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin m, (∑ j : Fin n, M i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private lemma isUnit_transpose_of {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit Mᵀ := by
  simpa only [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] using hM

private lemma inv_diagonal_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hw _)

private lemma trace_ratio_invariant_of_isUnit {n k : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hW : IsUnit (Wᵀ * M * W)) (hR : IsUnit R) :
    IsUnit ((W * R)ᵀ * M * (W * R)) ∧
      (((W * R)ᵀ * M * (W * R))⁻¹ * ((W * R)ᵀ * N * (W * R))).trace =
        ((Wᵀ * M * W)⁻¹ * (Wᵀ * N * W)).trace := by
  have hRt : IsUnit Rᵀ := isUnit_transpose_of hR
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRt_det : IsUnit Rᵀ.det := (Matrix.isUnit_iff_isUnit_det Rᵀ).mp hRt
  have hW_det : IsUnit (Wᵀ * M * W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hM_fac : (W * R)ᵀ * M * (W * R) = Rᵀ * (Wᵀ * M * W) * R := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hN_fac : (W * R)ᵀ * N * (W * R) = Rᵀ * (Wᵀ * N * W) * R := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hunit : IsUnit ((W * R)ᵀ * M * (W * R)) := by
    rw [hM_fac]
    exact (hRt.mul hW).mul hR
  have hinv : ((W * R)ᵀ * M * (W * R))⁻¹ = R⁻¹ * (Wᵀ * M * W)⁻¹ * Rᵀ⁻¹ := by
    rw [hM_fac]
    refine Matrix.inv_eq_right_inv ?_
    calc (Rᵀ * (Wᵀ * M * W) * R) * (R⁻¹ * (Wᵀ * M * W)⁻¹ * Rᵀ⁻¹)
        = Rᵀ * (Wᵀ * M * W) * (R * R⁻¹) * (Wᵀ * M * W)⁻¹ * Rᵀ⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * ((Wᵀ * M * W) * (Wᵀ * M * W)⁻¹) * Rᵀ⁻¹ := by
          rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hW_det, Matrix.mul_one, Matrix.mul_nonsing_inv Rᵀ hRt_det]
  refine ⟨hunit, ?_⟩
  rw [hinv, hN_fac]
  have hprod : (R⁻¹ * (Wᵀ * M * W)⁻¹ * Rᵀ⁻¹) * (Rᵀ * (Wᵀ * N * W) * R) =
      R⁻¹ * (((Wᵀ * M * W)⁻¹ * (Wᵀ * N * W)) * R) := by
    calc (R⁻¹ * (Wᵀ * M * W)⁻¹ * Rᵀ⁻¹) * (Rᵀ * (Wᵀ * N * W) * R)
        = R⁻¹ * (Wᵀ * M * W)⁻¹ * (Rᵀ⁻¹ * Rᵀ) * (Wᵀ * N * W) * R := by
          simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (((Wᵀ * M * W)⁻¹ * (Wᵀ * N * W)) * R) := by
          rw [Matrix.nonsing_inv_mul Rᵀ hRt_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det,
    Matrix.mul_one]

private lemma sum_mul_le_sum_prefix_of_antitone {n k : ℕ} (hk : k ≤ n)
    {w : Fin n → ℝ} (hw : Antitone w) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hcsum : ∑ i : Fin n, c i = k) :
    ∑ i : Fin n, w i * c i ≤ ∑ j : Fin k, w (Fin.castLE hk j) := by
  rcases hk.eq_or_lt with rfl | hkn
  · have hc_one : ∀ i : Fin k, c i = 1 := fun i ↦ by
      have h0 : ∑ j : Fin k, (1 - c j) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          hcsum, sub_self]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ 1 - c j :=
        fun j _ ↦ sub_nonneg.mpr (hc1 j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
      linarith
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hc_one i, mul_one]
    rfl
  · let t : ℝ := w ⟨k, hkn⟩
    let d : Fin n → ℝ := fun i ↦ if i.1 < k then w i - t else 0
    have hpoint : ∀ i : Fin n, w i * c i - t * c i ≤ d i := fun i ↦ by
      dsimp only [d]
      split_ifs with hik
      · have hwt : 0 ≤ w i - t := sub_nonneg.mpr (hw (Fin.mk_le_mk.mpr hik.le))
        calc w i * c i - t * c i = (w i - t) * c i := by ring
          _ ≤ (w i - t) * 1 := mul_le_mul_of_nonneg_left (hc1 i) hwt
          _ = w i - t := mul_one _
      · have hwt : w i - t ≤ 0 := sub_nonpos.mpr (hw (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hik)))
        calc w i * c i - t * c i = (w i - t) * c i := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hwt (hc0 i)
    have hsum_le : ∑ i : Fin n, (w i * c i - t * c i) ≤ ∑ i : Fin n, d i :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    have hlhs : ∑ i : Fin n, (w i * c i - t * c i) = (∑ i : Fin n, w i * c i) - t * k := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcsum]
    have hrhs : ∑ i : Fin n, d i = (∑ j : Fin k, w (Fin.castLE hk j)) - t * k := by
      rw [← Finset.sum_filter]
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (w i - t) =
          ∑ j : Fin k, (w (Fin.castLE hk j) - t) := by
        symm
        refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
          (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_comm (k : ℝ) t]
    rw [hlhs, hrhs] at hsum_le
    linarith

end Helpers

/-! ### 1. Section 4.2 SVD Block Partition and Error Bounds -/

section Section42Bounds

/-- **SVD block partition and orthogonal-range squared spectral norm subadditivity**:
for any ordered thin SVD `S` of `A` and `k ≤ min m n`, splitting `A` at index `k` yields
`A = W_k * Ψ_k * Z_kᵀ + W_perp * Ψ_perp * Z_perpᵀ` with orthonormal-column blocks satisfying
`W_kᵀ * W_perp = 0` and `Z_kᵀ * Z_perp = 0`, and for every `Q_k : Matrix (Fin n) (Fin k) ℝ`,
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤ spectralNorm (W_k * Ψ_k * Z_kᵀ * (1 - Q_k * Q_kᵀ)) ^ 2
+ spectralNorm (W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_k * Q_kᵀ)) ^ 2`. -/
theorem gcur_sec42_svd_partition {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A) (hk : k ≤ min m n) :
    let W_k := leadingCols hk S.U
    let Z_k := leadingCols hk S.V
    let Ψ_k := Matrix.diagonal (fun j : Fin k ↦ S.s (Fin.castLE hk j))
    let W_perp := tailCols hk S.U
    let Z_perp := tailCols hk S.V
    let Ψ_perp := Matrix.diagonal (fun j : Fin (min m n - k) ↦ S.s ⟨k + j.1, by omega⟩)
    A = W_k * Ψ_k * Z_kᵀ + W_perp * Ψ_perp * Z_perpᵀ ∧
      W_k.IsOrthonormalCols ∧ Z_k.IsOrthonormalCols ∧
      W_perp.IsOrthonormalCols ∧ Z_perp.IsOrthonormalCols ∧
      W_kᵀ * W_perp = 0 ∧ Z_kᵀ * Z_perp = 0 ∧
      ∀ Q_k : Matrix (Fin n) (Fin k) ℝ,
        spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
          spectralNorm (W_k * Ψ_k * Z_kᵀ * (1 - Q_k * Q_kᵀ)) ^ 2 +
            spectralNorm (W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_k * Q_kᵀ)) ^ 2 := by
  intro W_k Z_k Ψ_k W_perp Z_perp Ψ_perp
  have hA_split : A = W_k * Ψ_k * Z_kᵀ + W_perp * Ψ_perp * Z_perpᵀ := by
    rw [hS.1.2.2.2, CompactSVD.eval_def]
    exact matrix_mul_diagonal_mul_transpose_split hk S.U S.s S.V
  have hW_orth : W_kᵀ * W_perp = 0 := prefixCols_transpose_mul_tailCols hk hS.1.1
  have hZ_orth : Z_kᵀ * Z_perp = 0 := prefixCols_transpose_mul_tailCols hk hS.1.2.1
  refine ⟨hA_split, hS.1.1.leadingCols hk, hS.1.2.1.leadingCols hk, hS.1.1.tailCols hk,
    hS.1.2.1.tailCols hk, hW_orth, hZ_orth, fun Q_k ↦ ?_⟩
  let P := (1 : Matrix (Fin n) (Fin n) ℝ) - Q_k * Q_kᵀ
  let M₁ := W_k * Ψ_k * Z_kᵀ * P
  let M₂ := W_perp * Ψ_perp * Z_perpᵀ * P
  have hAP_eq : A * P = M₁ + M₂ := by
    rw [hA_split, Matrix.add_mul]
  rw [hAP_eq]
  refine spectralNorm_sq_le_of_forall (by positivity) fun v ↦ ?_
  have hadd : (M₁ + M₂).toEuclideanLin v = M₁.toEuclideanLin v + M₂.toEuclideanLin v := by
    rw [map_add, LinearMap.add_apply]
  have horth : ⟪M₁.toEuclideanLin v, M₂.toEuclideanLin v⟫_ℝ = 0 := by
    let x₁ : EuclideanSpace ℝ (Fin k) := (Ψ_k * Z_kᵀ * P).toEuclideanLin v
    let x₂ : EuclideanSpace ℝ (Fin (min m n - k)) := (Ψ_perp * Z_perpᵀ * P).toEuclideanLin v
    have hM1 : M₁.toEuclideanLin v = W_k.toEuclideanLin x₁ := by
      apply WithLp.ofLp_injective 2
      simp only [M₁, x₁, toEuclideanLin, toLpLin_apply, Matrix.mul_assoc, mulVec_mulVec]
    have hM2 : M₂.toEuclideanLin v = W_perp.toEuclideanLin x₂ := by
      apply WithLp.ofLp_injective 2
      simp only [M₂, x₂, toEuclideanLin, toLpLin_apply, Matrix.mul_assoc, mulVec_mulVec]
    have hconj : W_kᵀ = W_kᴴ := (conjTranspose_eq_transpose_of_trivial W_k).symm
    have hmul :
        (W_kᵀ * W_perp).toEuclideanLin x₂ = W_kᵀ.toEuclideanLin (W_perp.toEuclideanLin x₂) := by
      apply WithLp.ofLp_injective 2
      simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    rw [hM1, hM2, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← hconj, ← hmul, hW_orth, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖(M₁ + M₂).toEuclideanLin v‖ ^ 2 =
      ‖M₁.toEuclideanLin v‖ ^ 2 + ‖M₂.toEuclideanLin v‖ ^ 2 := by
    rw [hadd, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have h1 : ‖M₁.toEuclideanLin v‖ ^ 2 ≤ spectralNorm M₁ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M₁ v) 2
  have h2 : ‖M₂.toEuclideanLin v‖ ^ 2 ≤ spectralNorm M₂ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M₂ v) 2
  linarith

/-- **Eckart–Young lower bound on residual projection error**:
`A.singularValue k ^ 2 ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2`. -/
theorem gcur_sec42_svd_lower_bound {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q_k : Matrix (Fin n) (Fin k) ℝ) :
    A.singularValue k ^ 2 ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 :=
  singularValue_sq_le_spectralNorm_mul_one_sub_sq A Q_k

/-- **SVD subspace-angle upper bound**: for any ordered thin SVD `S` of `A`, `k ≤ min m n`, and
orthonormal-column `Q_k : Matrix (Fin n) (Fin k) ℝ`,
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤ A.singularValue k ^ 2 +
spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2`. -/
theorem gcur_sec42_svd_subspace_angle_bound {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A) (hk : k ≤ min m n)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols) :
    let 𝒵_k := LinearMap.range (leadingCols hk S.V).toEuclideanLin
    let 𝒬_k := LinearMap.range Q_k.toEuclideanLin
    spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
      A.singularValue k ^ 2 +
        spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 := by
  dsimp only
  rw [prefixCols_eq_deimPrefixMatrix]
  exact spectralNorm_mul_one_sub_sq_le_add_sin_maxPrincipalAngle hS hk hQ

/-- **Per-vector principal-angle formula and refined SVD upper bound**: for any ordered thin SVD `S`
of `A`, `k ≤ min m n`, and orthonormal-column `Q_k`, each `j < k` satisfies
`Real.sin ((span {z j}).principalAngles 𝒬_k 0) = ‖(1 - Q_k * Q_kᵀ).toEuclideanLin (z j)‖` and
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤ A.singularValue k ^ 2 +
∑ j : Fin k, A.singularValue j ^ 2 * Real.sin ((span {z j}).principalAngles 𝒬_k 0) ^ 2`. -/
theorem gcur_sec42_svd_vector_angle_bound {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A) (hk : k ≤ min m n)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols) :
    let 𝒬_k := LinearMap.range Q_k.toEuclideanLin
    let z : Fin k → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ WithLp.toLp 2 (fun i ↦ S.V i (Fin.castLE hk j))
    (∀ j : Fin k,
      Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) =
        ‖(1 - Q_k * Q_kᵀ).toEuclideanLin (z j)‖) ∧
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
        A.singularValue k ^ 2 +
          ∑ j : Fin k,
            A.singularValue j ^ 2 *
              Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2 := by
  intro 𝒬_k z
  refine ⟨fun j ↦ ?_, spectralNorm_mul_one_sub_sq_le_add_sum_sin_principalAngles hS hk hQ⟩
  have hz_norm : ‖z j‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hdot := hS.1.dotProduct_col_V (Fin.castLE hk j) (Fin.castLE hk j)
    simp only [↓reduceIte] at hdot
    rw [EuclideanSpace.norm_sq_eq]
    simp only [z, Real.norm_eq_abs, sq_abs]
    simpa only [sq, dotProduct, one_pow, one_mul] using hdot
  exact sin_principalAngles_span_singleton_zero hQ hz_norm

/-- **Combined SVD subspace-angle and per-vector error bounds**: unites the Eckart–Young lower
bound, the largest-principal-angle upper bound, and the refined per-vector principal-angle upper
bound for `spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2`. -/
theorem gcur_sec42_proposition {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A) (hk : k ≤ min m n)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols) :
    let 𝒵_k := LinearMap.range (leadingCols hk S.V).toEuclideanLin
    let 𝒬_k := LinearMap.range Q_k.toEuclideanLin
    let z : Fin k → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ WithLp.toLp 2 (fun i ↦ S.V i (Fin.castLE hk j))
    A.singularValue k ^ 2 ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ∧
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
        A.singularValue k ^ 2 +
          spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 ∧
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
        A.singularValue k ^ 2 +
          ∑ j : Fin k,
            A.singularValue j ^ 2 *
              Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2 :=
  ⟨gcur_sec42_svd_lower_bound A Q_k,
   gcur_sec42_svd_subspace_angle_bound hS hk hQ,
   (gcur_sec42_svd_vector_angle_bound hS hk hQ).2⟩

/-- **Exact attainment when `range Q_k = range Z_k`**: when `Q_k` has orthonormal columns and
spans the same column space as the leading `k` right singular vectors `leadingCols hk S.V`, the sine
of the largest principal angle vanishes and
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) = A.singularValue k`. -/
theorem gcur_sec42_eq_singularValue_of_range_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A) (hk : k ≤ min m n)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols)
    (hrange :
      LinearMap.range Q_k.toEuclideanLin = LinearMap.range (leadingCols hk S.V).toEuclideanLin) :
    Real.sin ((LinearMap.range (leadingCols hk S.V).toEuclideanLin).maxPrincipalAngle
      (LinearMap.range Q_k.toEuclideanLin)) = 0 ∧
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) = A.singularValue k := by
  have hsin : Real.sin ((LinearMap.range (leadingCols hk S.V).toEuclideanLin).maxPrincipalAngle
      (LinearMap.range Q_k.toEuclideanLin)) = 0 := by
    rw [(Submodule.maxPrincipalAngle_eq_zero_iff _ _).mpr hrange.symm, Real.sin_zero]
  have hlow := gcur_sec42_svd_lower_bound A Q_k
  have hup := gcur_sec42_svd_subspace_angle_bound hS hk hQ
  dsimp only at hup
  rw [hsin, zero_pow two_ne_zero, mul_zero, add_zero] at hup
  have hsq : spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 = A.singularValue k ^ 2 :=
    le_antisymm hup hlow
  exact ⟨hsin, (sq_eq_sq₀ (spectralNorm_nonneg _) (A.singularValue_nonneg k)).mp hsq⟩

end Section42Bounds

/-! ### 2. Orthogonal Right Singular Spaces with Large Principal Angle -/

section LargeSinExample

private lemma sec42_example_gsvd_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 20, 300]
    let yvec : Fin 3 → ℝ := ![Real.sqrt 2, 2 * Real.sqrt 101, 3 * Real.sqrt 10001]
    let xvec : Fin 3 → ℝ :=
      ![1 / Real.sqrt 2, 1 / (2 * Real.sqrt 101), 1 / (3 * Real.sqrt 10001)]
    let γ : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 101, 1 / Real.sqrt 10001]
    let σ : Fin 3 → ℝ := ![1 / Real.sqrt 2, 10 / Real.sqrt 101, 100 / Real.sqrt 10001]
    let D : VanLoanGSVD 3 3 3 := ⟨1, 1, Matrix.diagonal xvec, γ, σ⟩
    D.IsGSVD A B ∧ D.Y = Matrix.diagonal yvec := by
  intro A B yvec xvec γ σ D
  have hc0_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hc1_pos : (0 : ℝ) < Real.sqrt 101 := by positivity
  have hc2_pos : (0 : ℝ) < Real.sqrt 10001 := by positivity
  have hXY : Matrix.diagonal xvec * Matrix.diagonal yvec = 1 ∧
      Matrix.diagonal yvec * Matrix.diagonal xvec = 1 := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      fin_cases i
      · simp [xvec, yvec, hc0_pos.ne']
      · simp [xvec, yvec]; field_simp
      · simp [xvec, yvec]; field_simp
    · rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      fin_cases i
      · simp [xvec, yvec, hc0_pos.ne']
      · simp [xvec, yvec]; field_simp
      · simp [xvec, yvec]; field_simp
  have hDY_t : D.Yᵀ = Matrix.diagonal yvec := by
    rw [VanLoanGSVD.transpose_Y]
    exact Matrix.inv_eq_right_inv hXY.1
  have hDY : D.Y = Matrix.diagonal yvec := by
    have ht := congrArg Matrix.transpose hDY_t
    rwa [Matrix.transpose_transpose, Matrix.diagonal_transpose] at ht
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by
    have h1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hc0_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 1 / Real.sqrt 101 ≤ 1 := (div_le_one hc1_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : 1 / Real.sqrt 10001 ≤ 1 := (div_le_one hc2_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h1⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 101; positivity, h2⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 10001; positivity, h3⟩
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by
    have h1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hc0_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 10 / Real.sqrt 101 ≤ 1 := (div_le_one hc1_pos).mpr <| by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : 100 / Real.sqrt 10001 ≤ 1 := (div_le_one hc2_pos).mpr <| by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h1⟩
    · exact ⟨by change 0 ≤ 10 / Real.sqrt 101; positivity, h2⟩
    · exact ⟨by change 0 ≤ 100 / Real.sqrt 10001; positivity, h3⟩
  have hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by
    have hs0 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs1 : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 10001 ^ 2 = 10001 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · change (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1
      rw [div_pow, one_pow, hs0]; norm_num
    · change (1 / Real.sqrt 101) ^ 2 + (10 / Real.sqrt 101) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hs1]; norm_num
    · change (1 / Real.sqrt 10001) ^ 2 + (100 / Real.sqrt 10001) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hs2]; norm_num
  have hγ_01 : γ 1 ≤ γ 0 := by
    change 1 / Real.sqrt 101 ≤ 1 / Real.sqrt 2
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_12 : γ 2 ≤ γ 1 := by
    change 1 / Real.sqrt 10001 ≤ 1 / Real.sqrt 101
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hσ_01 : σ 0 ≤ σ 1 := by
    change 1 / Real.sqrt 2 ≤ 10 / Real.sqrt 101
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hσ_12 : σ 1 ≤ σ 2 := by
    change 10 / Real.sqrt 101 ≤ 100 / Real.sqrt 10001
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_anti : Antitone γ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hγ_01
    · exact hγ_12.trans hγ_01
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hγ_12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hσ_mono : Monotone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hσ_01
    · exact hσ_01.trans hσ_12
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hσ_12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hA_gsvd : A = D.U * D.gammaMat * D.Yᵀ := by
    rw [hDY_t]; change A = 1 * Matrix.diagonal γ * Matrix.diagonal yvec
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal ![1, 2, 3] = Matrix.diagonal fun i ↦ γ i * yvec i
    congr 1; ext i; fin_cases i <;> simp [γ, yvec] <;> field_simp
  have hB_gsvd : B = D.V * D.sigmaMat * D.Yᵀ := by
    rw [hDY_t]; change B = 1 * Matrix.diagonal σ * Matrix.diagonal yvec
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal ![1, 20, 300] = Matrix.diagonal fun i ↦ σ i * yvec i
    congr 1; ext i; fin_cases i <;> simp [σ, yvec] <;> field_simp <;> norm_num
  exact ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
    ⟨⟨Matrix.diagonal xvec, Matrix.diagonal yvec, hXY.1, hXY.2⟩, rfl⟩,
    hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hA_gsvd, hB_gsvd⟩, hDY⟩

/-- **Explicit diagonal example with maximal subspace angle `sin = 1`**: for `A = diag(1, 2, 3)`
and `B = diag(1, 20, 300)`, `A * B⁻¹ = diag(1, 1/10, 1/100)`, the leading right singular vector of
`A` is `e₂`, the leading right generalized singular vector (and leading right singular vector of
`A * B⁻¹`) spans `e₀`, so `sin θ_max(Z₁, Q₁) = 1` and
`A.singularValue 1 = 2 < 3 = spectralNorm (A * (1 - Q₁ * Q₁ᵀ))`. -/
theorem gcur_sec42_example_large_sin :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 20, 300]
    let Z_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1]]
    let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    A * B⁻¹ = Matrix.diagonal ![1, 1 / 10, 1 / 100] ∧
      (∃ S : CompactSVD 3 3 3, S.IsOrderedThinSVD A ∧
        leadingCols (by decide : 1 ≤ 3) S.V = Z_1) ∧
      (∃ (D : VanLoanGSVD 3 3 3) (S_quot : CompactSVD 3 3 3),
        D.IsGSVD A B ∧ S_quot.IsOrderedThinSVD (A * B⁻¹) ∧
          Q_1.IsOrthonormalCols ∧
          Q_1 = leadingCols (by decide : 1 ≤ 3) S_quot.V ∧
          LinearMap.range Q_1.toEuclideanLin =
            LinearMap.range (leadingCols (by decide : 1 ≤ 3) D.Y).toEuclideanLin) ∧
      Real.sin ((LinearMap.range Z_1.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range Q_1.toEuclideanLin)) = 1 ∧
      spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) = 3 ∧
      A.singularValue 1 = 2 ∧
      A.singularValue 1 < spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 20, 300]
  let Z_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1]]
  let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  have hB_inv : B⁻¹ = Matrix.diagonal ![1, 1 / 20, 1 / 300] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    fin_cases i <;> norm_num
  have hAB_inv : A * B⁻¹ = Matrix.diagonal ![1, 1 / 10, 1 / 100] := by
    rw [hB_inv, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  let P_rev : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  have hPrev_orth : P_rev.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_rev, Matrix.mul_apply, Fin.sum_univ_three]
  let S : CompactSVD 3 3 3 := ⟨P_rev, ![3, 2, 1], P_rev⟩
  have hS_anti : Antitone S.s := fun i j hij ↦ by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [S]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  have hS_eval : A = S.eval := by
    rw [CompactSVD.eval_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, S, P_rev, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  have hS : S.IsOrderedThinSVD A :=
    ⟨⟨hPrev_orth, hPrev_orth, fun i ↦ by fin_cases i <;> norm_num [S], hS_eval⟩, hS_anti⟩
  have hZ1_eq : leadingCols (by decide : 1 ≤ 3) S.V = Z_1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, P_rev, Z_1, leadingCols_apply]
  have hc0_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  let yvec : Fin 3 → ℝ := ![Real.sqrt 2, 2 * Real.sqrt 101, 3 * Real.sqrt 10001]
  let D : VanLoanGSVD 3 3 3 :=
    ⟨1, 1, Matrix.diagonal
      ![1 / Real.sqrt 2, 1 / (2 * Real.sqrt 101), 1 / (3 * Real.sqrt 10001)],
      ![1 / Real.sqrt 2, 1 / Real.sqrt 101, 1 / Real.sqrt 10001],
      ![1 / Real.sqrt 2, 10 / Real.sqrt 101, 100 / Real.sqrt 10001]⟩
  obtain ⟨hD, hDY⟩ := sec42_example_gsvd_witness
  have hDY_eq : D.Y = Matrix.diagonal yvec := hDY
  let S_quot : CompactSVD 3 3 3 := ⟨1, ![1, 1 / 10, 1 / 100], 1⟩
  have hSq_anti : Antitone S_quot.s := fun i j hij ↦ by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [S_quot]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  have hSq : S_quot.IsOrderedThinSVD (A * B⁻¹) := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> norm_num [S_quot], ?_⟩, hSq_anti⟩
    rw [hAB_inv, CompactSVD.eval_def]; simp [S_quot]
  have hQ1_orth : Q_1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Q_1, Matrix.mul_apply, Fin.sum_univ_three]
  have hZ1_orth : Z_1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Z_1, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ1_eq : Q_1 = leadingCols (by decide : 1 ≤ 3) S_quot.V := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q_1, S_quot, leadingCols_apply, Matrix.one_apply]
  have hrange_Q : LinearMap.range Q_1.toEuclideanLin =
      LinearMap.range (leadingCols (by decide : 1 ≤ 3) D.Y).toEuclideanLin := by
    ext v; simp only [LinearMap.mem_range, toEuclideanLin, toLpLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(1 / Real.sqrt 2) • w, ?_⟩
      apply WithLp.ofLp_injective 2; ext i
      rw [hDY_eq]
      fin_cases i <;>
        simp [Q_1, yvec, leadingCols_apply, Matrix.mulVec, dotProduct, hc0_pos.ne']
    · rintro ⟨w, rfl⟩
      refine ⟨Real.sqrt 2 • w, ?_⟩
      apply WithLp.ofLp_injective 2; ext i
      rw [hDY_eq]
      fin_cases i <;>
        simp [Q_1, yvec, leadingCols_apply, Matrix.mulVec, dotProduct]
  have hQ1_mul : Q_1 * Q_1ᵀ = Matrix.diagonal ![1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q_1, Matrix.mul_apply]
  have hsin_eq : Real.sin ((LinearMap.range Z_1.toEuclideanLin).maxPrincipalAngle
      (LinearMap.range Q_1.toEuclideanLin)) = 1 := by
    rw [Submodule.sin_maxPrincipalAngle]
    refine le_antisymm (Submodule.projectionGap_le_one _ _) ?_
    rw [Submodule.projectionGap_def,
      ← hZ1_orth.toEuclideanLin_mul_transpose_eq_starProjection,
      ← hQ1_orth.toEuclideanLin_mul_transpose_eq_starProjection]
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have hZ1_mul : Z_1 * Z_1ᵀ = Matrix.diagonal ![0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z_1, Matrix.mul_apply]
    have hval : ((LinearMap.toContinuousLinearMap (Z_1 * Z_1ᵀ).toEuclideanLin -
        LinearMap.toContinuousLinearMap (Q_1 * Q_1ᵀ).toEuclideanLin) e₂) = e₂ := by
      rw [hZ1_mul, hQ1_mul]; apply WithLp.ofLp_injective 2; ext i
      change (Matrix.diagonal ![0, 0, 1] *ᵥ e₂.ofLp) i -
        (Matrix.diagonal ![1, 0, 0] *ᵥ e₂.ofLp) i = e₂.ofLp i
      fin_cases i <;> simp [e₂, Matrix.mulVec_diagonal]
    have hle := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Z_1 * Z_1ᵀ).toEuclideanLin -
        LinearMap.toContinuousLinearMap (Q_1 * Q_1ᵀ).toEuclideanLin) e₂
    rwa [hval, he₂, mul_one] at hle
  have hres_eq : A * (1 - Q_1 * Q_1ᵀ) = Matrix.diagonal ![0, 2, 3] := by
    rw [hQ1_mul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    change Matrix.diagonal ![1, 2, 3] * Matrix.diagonal ((fun _ ↦ (1 : ℝ)) - ![1, 0, 0]) =
      Matrix.diagonal ![0, 2, 3]
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> norm_num
  have hres_norm : spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) = 3 := by
    rw [hres_eq, spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa only [Real.norm_eq_abs] using
        (by norm_num : (3 : ℝ) ≤ ‖(![0, 2, 3] : Fin 3 → ℝ) 2‖).trans
          (norm_le_pi_norm (![0, 2, 3] : Fin 3 → ℝ) 2)
  have hsv1 : A.singularValue 1 = 2 := by
    rw [singularValue_def, ← hS.singularValues_eq ⟨1, by decide⟩]; simp [S]
  have hlt : A.singularValue 1 < spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) := by
    rw [hsv1, hres_norm]; norm_num
  exact ⟨hAB_inv, ⟨S, hS, hZ1_eq⟩, ⟨D, S_quot, hD, hSq, hQ1_orth, hQ1_eq, hrange_Q⟩,
    hsin_eq, hres_norm, hsv1, hlt⟩

end LargeSinExample

/-! ### 3. Colored-Noise Setup and Experiment 5.3 (``) Trace-Ratio Maximization -/

section IntroAndTraceRatio

/-- **Colored-noise rank-2 setup**: `A₀` has rank `2`, `C₀` is symmetric positive definite, `C₀` is
not a scalar multiple of the identity matrix, and `C₀ = Rᵀ * R` for an upper-triangular matrix `R`
with strictly positive diagonal entries. -/
theorem gcur_intro_example1_colored_noise :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 1], ![0, 2, 2], ![1, 1, 2]]
    let C₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 4 / 5, 3 / 10], ![4 / 5, 1, 4 / 5], ![3 / 10, 4 / 5, 1]]
    A₀.rank = 2 ∧ C₀.PosDef ∧
      (¬ ∃ c : ℝ, C₀ = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
        R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = C₀ := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 1], ![0, 2, 2], ![1, 1, 2]]
  let C₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 4 / 5, 3 / 10], ![4 / 5, 1, 4 / 5], ![3 / 10, 4 / 5, 1]]
  let B₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![1, 1]]
  let C_fac : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  let P₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  have hA₀_fac : A₀ = B₀ * C_fac := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, B₀, C_fac, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hB₀_fac : B₀ = A₀ * P₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, B₀, P₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hB₀_inj : Function.Injective B₀.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp only [B₀, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i
    · change x 0 = y 0; linarith
    · change x 1 = y 1; linarith
  have hB₀_rank : B₀.rank = 2 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hB₀_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hA₀_rank : A₀.rank = 2 := by
    have hle : A₀.rank ≤ 2 := by
      rw [hA₀_fac]
      exact (Matrix.rank_mul_le_left B₀ C_fac).trans_eq hB₀_rank
    have hge : 2 ≤ A₀.rank := by
      rw [← hB₀_rank, hB₀_fac]
      exact Matrix.rank_mul_le_left A₀ P₀
    exact le_antisymm hle hge
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 4 / 5, 3 / 10], ![0, 3 / 5, 14 / 15], ![0, 0, Real.sqrt (7 / 180)]]
  have hR_tri : R.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [R, Matrix.of_apply] at hij ⊢ <;>
      first | rfl | exact absurd hij (by decide)
  have hR_pos : ∀ i, 0 < R i i := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) < 1; norm_num
    · change (0 : ℝ) < 3 / 5; norm_num
    · change 0 < Real.sqrt (7 / 180); positivity
  have hR_gram : Rᵀ * R = C₀ := by
    have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    have hsq180 : Real.sqrt 180 * Real.sqrt 180 = 180 := Real.mul_self_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [R, C₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals norm_num
    rw [div_mul_div_comm, hsq7, hsq180]
    norm_num
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_pos i).ne'
  have hR_inj : Function.Injective R.mulVec := Matrix.mulVec_injective_of_isUnit hR_unit
  have hC₀_posDef : C₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [← hR_gram, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    · have hRx : R *ᵥ x ≠ 0 := fun h0 ↦ hx (hR_inj (h0.trans (Matrix.mulVec_zero R).symm))
      have hdot : star x ⬝ᵥ C₀ *ᵥ x = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
        rw [← hR_gram, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hdot]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h0 ↦
        hRx (funext fun i ↦ mul_self_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h0.symm i
            (Finset.mem_univ i)))
  have hC₀_not_smul : ¬ ∃ c : ℝ, C₀ = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rintro ⟨c, hc⟩
    have h01 := congrFun (congrFun hc 0) 1
    simp only [C₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  exact ⟨hA₀_rank, hC₀_posDef, hC₀_not_smul, R, hR_tri, hR_pos, hR_gram⟩

/-- Trace-ratio maximization objective `Tr[(Uᵀ Bᵀ B U)⁻¹ (Uᵀ Aᵀ A U)]` for matrices `A` and `B`
sharing column dimension `n`. -/
noncomputable def gcurTraceRatioObj {m d n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ((Uᵀ * (Bᵀ * B) * U)⁻¹ * (Uᵀ * (Aᵀ * A) * U)).trace

/-- Definitional expansion of `gcurTraceRatioObj`. -/
theorem gcurTraceRatioObj_def {m d n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ) :
    gcurTraceRatioObj A B U = ((Uᵀ * (Bᵀ * B) * U)⁻¹ * (Uᵀ * (Aᵀ * A) * U)).trace := by rfl

@[simp, grind =]
theorem gcurTraceRatioObj_zero_left {m d n k : ℕ} (B : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) :
    gcurTraceRatioObj (0 : Matrix (Fin m) (Fin n) ℝ) B U = 0 := by
  simp [gcurTraceRatioObj_def]

@[simp, grind =]
theorem gcurTraceRatioObj_zero_mid {m d n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) :
    gcurTraceRatioObj A (0 : Matrix (Fin d) (Fin n) ℝ) U = 0 := by
  simp [gcurTraceRatioObj_def]

@[simp, grind =]
theorem gcurTraceRatioObj_zero_right {m d n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    gcurTraceRatioObj A B (0 : Matrix (Fin n) (Fin k) ℝ) = 0 := by
  simp [gcurTraceRatioObj_def]

private lemma gcurTraceRatioObj_le_of_isOrthonormalCols {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (hk : k ≤ n)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : U.IsOrthonormalCols) :
    gcurTraceRatioObj A B U ≤
      ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2 := by
  have hσ_pos : ∀ i : Fin n, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hσ_unit : IsUnit D.sigmaMat := by
    rw [VanLoanGSVD.sigmaMat_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i ↦ Ne.isUnit (hσ_pos i).ne'
  have hσ_inv : D.sigmaMat⁻¹ = Matrix.diagonal (fun i ↦ (D.σ i)⁻¹) := by
    rw [VanLoanGSVD.sigmaMat_def]
    exact inv_diagonal_of_ne_zero fun i ↦ (hσ_pos i).ne'
  let Λ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ D.γ i ^ 2 / D.σ i ^ 2)
  let W : Matrix (Fin n) (Fin k) ℝ := D.sigmaMat * D.Yᵀ * U
  have hW_B : Uᵀ * (Bᵀ * B) * U = Wᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * W := by
    rw [h.transpose_mul_self_eq_Y_sigma, Matrix.mul_one]
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hratio : (D.gammaMat * D.sigmaMat⁻¹)ᵀ * (D.gammaMat * D.sigmaMat⁻¹) = Λ := by
    rw [VanLoanGSVD.gammaMat_def, hσ_inv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hσ_det : IsUnit D.sigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hσ_unit
  have hW_A : Uᵀ * (Aᵀ * A) * U = Wᵀ * Λ * W := by
    have hfac : D.gammaMat * D.Yᵀ * U = (D.gammaMat * D.sigmaMat⁻¹) * W := by
      calc D.gammaMat * D.Yᵀ * U
          = D.gammaMat * (D.sigmaMat⁻¹ * D.sigmaMat) * D.Yᵀ * U := by
            rw [Matrix.nonsing_inv_mul D.sigmaMat hσ_det, Matrix.mul_one]
        _ = (D.gammaMat * D.sigmaMat⁻¹) * W := by simp only [W, Matrix.mul_assoc]
    calc Uᵀ * (Aᵀ * A) * U
        = (D.gammaMat * D.Yᵀ * U)ᵀ * (D.gammaMat * D.Yᵀ * U) := by
          rw [h.transpose_mul_self_eq_Y_gamma]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Wᵀ * ((D.gammaMat * D.sigmaMat⁻¹)ᵀ * (D.gammaMat * D.sigmaMat⁻¹)) * W := by
          rw [hfac, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * Λ * W := by rw [hratio]
  have hW_inj : Function.Injective W.mulVec := by
    have hYt_inj : Function.Injective D.Yᵀ.mulVec :=
      Matrix.mulVec_injective_of_isUnit (isUnit_transpose_of h.isUnit_Y)
    have hσ_inj : Function.Injective D.sigmaMat.mulVec :=
      Matrix.mulVec_injective_of_isUnit hσ_unit
    intro x y hxy
    exact hU.mulVec_injective (hYt_inj (hσ_inj
      (by simpa only [W, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hxy)))
  have hW_rank : W.rank = k := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hW_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨Q, R, hQ_unitary, hR_tri, _, hW_eq, hR_pos_imp⟩ := exists_thin_qr_factorization hk W
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ_unitary
    exact Matrix.isOrthonormalCols_iff.mpr hQ_unitary
  have hR_pos : ∀ j : Fin k, 0 < R j j := hR_pos_imp hW_rank
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  have hQ_gram : IsUnit (Qᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Q) := by
    rw [Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hQ]; exact isUnit_one
  have htr_eq : gcurTraceRatioObj A B U = (Qᵀ * Λ * Q).trace := by
    rw [gcurTraceRatioObj_def, hW_B, hW_A, hW_eq,
      (trace_ratio_invariant_of_isUnit (1 : Matrix (Fin n) (Fin n) ℝ) Λ hQ_gram hR_unit).2,
      Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hQ, inv_one, Matrix.one_mul]
  rw [htr_eq]
  let c : Fin n → ℝ := fun i ↦ ∑ j : Fin k, Q i j ^ 2
  have htr_diag : (Qᵀ * Λ * Q).trace = ∑ i : Fin n, (D.γ i ^ 2 / D.σ i ^ 2) * c i := by
    rw [Matrix.trace, Matrix.mul_assoc]
    calc ∑ j : Fin k, (Qᵀ * (Λ * Q)) j j
        = ∑ j : Fin k, ∑ i : Fin n, Qᵀ j i * (Λ * Q) i j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
      _ = ∑ j : Fin k, ∑ i : Fin n, Q i j * ((D.γ i ^ 2 / D.σ i ^ 2) * Q i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.transpose_apply, Matrix.diagonal_mul]
      _ = ∑ i : Fin n, ∑ j : Fin k, (D.γ i ^ 2 / D.σ i ^ 2) * Q i j ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin n, (D.γ i ^ 2 / D.σ i ^ 2) * c i :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hc1 : ∀ i, c i ≤ 1 := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    have hnorm_Q : ‖Qᵀ.toEuclideanLin eᵢ‖ ^ 2 = c i := by
      rw [norm_toEuclideanLin_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [eᵢ, EuclideanSpace.single, Matrix.transpose_apply]
    have hle_spec : ‖Qᵀ.toEuclideanLin eᵢ‖ ≤ 1 := by
      calc ‖Qᵀ.toEuclideanLin eᵢ‖ ≤ spectralNorm Qᵀ * ‖eᵢ‖ :=
            norm_toEuclideanLin_le_spectralNorm Qᵀ eᵢ
        _ = spectralNorm Q * 1 := by simp [eᵢ]
        _ ≤ 1 := by rw [mul_one]; exact hQ.spectralNorm_le_one
    rw [← hnorm_Q]
    exact (pow_le_pow_left₀ (norm_nonneg _) hle_spec 2).trans_eq (one_pow 2)
  have hcsum : ∑ i : Fin n, c i = k := by
    calc ∑ i : Fin n, ∑ j : Fin k, Q i j ^ 2
        = ∑ j : Fin k, ∑ i : Fin n, Q i j * Q i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ sq _
      _ = ∑ j : Fin k, (Qᵀ * Q) j j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ _j : Fin k, (1 : ℝ) := by rw [Matrix.isOrthonormalCols_iff.mp hQ]; simp
      _ = k := by simp
  have hanti_w : Antitone (fun i : Fin n ↦ D.γ i ^ 2 / D.σ i ^ 2) := fun a b hab ↦ by
    have hdiv : D.γ b / D.σ b ≤ D.γ a / D.σ a :=
      div_le_div₀ (h.2.2.2.1 a).1 (h.2.2.2.2.2.2.1 hab) (hσ_pos a) (h.2.2.2.2.2.2.2.1 hab)
    simpa only [div_pow] using
      pow_le_pow_left₀ (div_nonneg (h.2.2.2.1 b).1 (hσ_pos b).le) hdiv 2
  rw [htr_diag]
  exact sum_mul_le_sum_prefix_of_antitone hk hanti_w hc0 hc1 hcsum

/-- **Trace-ratio maximization via GSVD**: when `D.IsGSVD A B`, `B.rank = n`, and `k ≤ n`,
1. `gcurTraceRatioObj A B` is invariant under invertible `k × k` right basis changes `U * R` for
   injective `U : Matrix (Fin n) (Fin k) ℝ`;
2. every orthonormal-column `U` renders `Uᵀ * (Bᵀ * B) * U` invertible and satisfies
   `gcurTraceRatioObj A B U ≤ ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2`;
3. the leading `k` right generalized singular vectors `leadingCols hk D.X` attain this maximum,
   and there exists an orthonormal-column `U_hat` spanning `range (leadingCols hk D.X).mulVecLin`
   that attains the exact same global maximum. -/
theorem gcur_exp3_trace_ratio_max {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (hk : k ≤ n) :
    (∀ (U : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      Function.Injective U.mulVec → IsUnit R →
      IsUnit (Uᵀ * (Bᵀ * B) * U) ∧
        gcurTraceRatioObj A B (U * R) = gcurTraceRatioObj A B U) ∧
    (∀ U : Matrix (Fin n) (Fin k) ℝ, U.IsOrthonormalCols →
      IsUnit (Uᵀ * (Bᵀ * B) * U) ∧
        gcurTraceRatioObj A B U ≤
          ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2) ∧
    (gcurTraceRatioObj A B (leadingCols hk D.X) =
      ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2) ∧
    (∃ U_hat : Matrix (Fin n) (Fin k) ℝ,
      U_hat.IsOrthonormalCols ∧
      LinearMap.range U_hat.mulVecLin = LinearMap.range (leadingCols hk D.X).mulVecLin ∧
      gcurTraceRatioObj A B U_hat =
        ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2) := by
  have hB_inj : Function.Injective B.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective B).mp (by simpa only [Fintype.card_fin] using hB)
  have hunit_gram : ∀ U : Matrix (Fin n) (Fin k) ℝ,
      Function.Injective U.mulVec → IsUnit (Uᵀ * (Bᵀ * B) * U) := fun U hU ↦ by
    have hBU_inj : Function.Injective (B * U).mulVec := fun x y hxy ↦
      hU (hB_inj (by simpa only [Matrix.mulVec_mulVec] using hxy))
    have hgram : (B * U)ᴴ * (B * U) = Uᵀ * (Bᵀ * B) * U := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [← hgram]
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (B * U)).mpr hBU_inj
  have hbasis : ∀ (U : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      Function.Injective U.mulVec → IsUnit R →
      IsUnit (Uᵀ * (Bᵀ * B) * U) ∧
        gcurTraceRatioObj A B (U * R) = gcurTraceRatioObj A B U := fun U R hU hR ↦ by
    have hU_gram := hunit_gram U hU
    exact ⟨hU_gram, (trace_ratio_invariant_of_isUnit (Bᵀ * B) (Aᵀ * A) hU_gram hR).2⟩
  have hmax : ∀ U : Matrix (Fin n) (Fin k) ℝ, U.IsOrthonormalCols →
      IsUnit (Uᵀ * (Bᵀ * B) * U) ∧
        gcurTraceRatioObj A B U ≤
          ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2 := fun U hU ↦
    ⟨hunit_gram U hU.mulVec_injective, gcurTraceRatioObj_le_of_isOrthonormalCols h hB hk hU⟩
  have hσ_pos : ∀ i : Fin n, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  let X_k : Matrix (Fin n) (Fin k) ℝ := leadingCols hk D.X
  have hYX : D.Yᵀ * X_k = Matrix.of fun i j ↦ if i = Fin.castLE hk j then 1 else 0 := by
    ext i j
    have hij := congrFun (congrFun h.transpose_Y_mul_X i) (Fin.castLE hk j)
    simpa only [X_k, Matrix.mul_apply, leadingCols_apply, Matrix.one_apply, Matrix.of_apply] using
      hij
  have hX_B : X_kᵀ * (Bᵀ * B) * X_k =
      Matrix.diagonal (fun j : Fin k ↦ D.σ (Fin.castLE hk j) ^ 2) := by
    have hdiag : D.sigmaMatᵀ * D.sigmaMat = Matrix.diagonal (fun i ↦ D.σ i ^ 2) := by
      rw [VanLoanGSVD.transpose_sigmaMat, VanLoanGSVD.sigmaMat_def, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [h.transpose_mul_self_eq_Y_sigma]
    calc X_kᵀ * (D.Y * (D.sigmaMatᵀ * D.sigmaMat) * D.Yᵀ) * X_k
        = (D.Yᵀ * X_k)ᵀ * Matrix.diagonal (fun i ↦ D.σ i ^ 2) * (D.Yᵀ * X_k) := by
          rw [hdiag]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin k ↦ D.σ (Fin.castLE hk j) ^ 2) :=
          prefix_eye_transpose_mul_diag_mul hk (fun i ↦ D.σ i ^ 2) hYX
  have hX_A : X_kᵀ * (Aᵀ * A) * X_k =
      Matrix.diagonal (fun j : Fin k ↦ D.γ (Fin.castLE hk j) ^ 2) := by
    have hdiag : D.gammaMatᵀ * D.gammaMat = Matrix.diagonal (fun i ↦ D.γ i ^ 2) := by
      rw [VanLoanGSVD.transpose_gammaMat, VanLoanGSVD.gammaMat_def, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [h.transpose_mul_self_eq_Y_gamma]
    calc X_kᵀ * (D.Y * (D.gammaMatᵀ * D.gammaMat) * D.Yᵀ) * X_k
        = (D.Yᵀ * X_k)ᵀ * Matrix.diagonal (fun i ↦ D.γ i ^ 2) * (D.Yᵀ * X_k) := by
          rw [hdiag]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin k ↦ D.γ (Fin.castLE hk j) ^ 2) :=
          prefix_eye_transpose_mul_diag_mul hk (fun i ↦ D.γ i ^ 2) hYX
  have hX_val : gcurTraceRatioObj A B X_k =
      ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2 := by
    rw [gcurTraceRatioObj_def, hX_B, hX_A,
      inv_diagonal_of_ne_zero (fun j ↦ pow_ne_zero 2 (hσ_pos (Fin.castLE hk j)).ne'),
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hX_inj : Function.Injective X_k.mulVec := by
    intro x y hxy
    have h1 := congrArg (D.Yᵀ *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hYX] at h1
    ext j
    have hj := congrFun h1 (Fin.castLE hk j)
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_eq_single j,
      Finset.sum_eq_single j] at hj
    · simpa only [Matrix.of_apply, ↓reduceIte, one_mul] using hj
    · intro a _ ha
      simp [show Fin.castLE hk j ≠ Fin.castLE hk a from fun h ↦ ha (Fin.castLE_injective hk h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      simp [show Fin.castLE hk j ≠ Fin.castLE hk a from fun h ↦ ha (Fin.castLE_injective hk h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX_rank : X_k.rank = k := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hX_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨U_hat, R_hat, hU_unitary, hR_tri, _, hX_eq, hR_pos_imp⟩ :=
    exists_thin_qr_factorization hk X_k
  have hU_orth : U_hat.IsOrthonormalCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hU_unitary
    exact Matrix.isOrthonormalCols_iff.mpr hU_unitary
  have hR_pos : ∀ j : Fin k, 0 < R_hat j j := hR_pos_imp hX_rank
  have hR_unit : IsUnit R_hat := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  have hR_det : IsUnit R_hat.det := (Matrix.isUnit_iff_isUnit_det R_hat).mp hR_unit
  have hU_range : LinearMap.range U_hat.mulVecLin = LinearMap.range X_k.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨R_hat⁻¹ *ᵥ w, ?_⟩
      rw [hX_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv R_hat hR_det, Matrix.mul_one]
    · rintro ⟨w, rfl⟩
      exact ⟨R_hat *ᵥ w, by rw [Matrix.mulVec_mulVec, ← hX_eq]⟩
  have hU_eq : U_hat = X_k * R_hat⁻¹ := by
    calc U_hat = U_hat * (R_hat * R_hat⁻¹) := by
          rw [Matrix.mul_nonsing_inv R_hat hR_det, Matrix.mul_one]
      _ = X_k * R_hat⁻¹ := by rw [← Matrix.mul_assoc, ← hX_eq]
  have hU_val : gcurTraceRatioObj A B U_hat =
      ∑ j : Fin k, D.γ (Fin.castLE hk j) ^ 2 / D.σ (Fin.castLE hk j) ^ 2 := by
    rw [hU_eq, (hbasis X_k R_hat⁻¹ hX_inj (Matrix.isUnit_nonsing_inv_iff.mpr hR_unit)).2, hX_val]
  exact ⟨hbasis, hmax, hX_val, U_hat, hU_orth, hU_range, hU_val⟩

end IntroAndTraceRatio

end Papers.arxiv_2107_03126
