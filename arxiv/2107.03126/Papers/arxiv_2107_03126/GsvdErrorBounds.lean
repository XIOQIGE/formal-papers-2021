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

public import Papers.arxiv_2107_03126.Defs

/-!
# GSVD-Based Error Bounds for Generalized CUR Decomposition

Formalization of Section 4.3 (`Error Bounds in terms of the GSVD approximation`, lines 485–603)
of Perfect Y. Gidisu and Michiel E. Hochstenbach, *A Generalized CUR decomposition for matrix
pairs* (`gcur.tex`, `arXiv:2107.03126`), inside
`namespace Papers.arxiv_2107_03126`.

## Main declarations

- **Block QR partition of `D.Y` (`\eqref{eq:QR}`, `\eqref{eq:T_hat}`)**:
  `Papers.arxiv_2107_03126.gcurBlockTk`,
  `Papers.arxiv_2107_03126.gcurBlockT12`,
  `Papers.arxiv_2107_03126.gcurBlockT22`,
  `Papers.arxiv_2107_03126.gcurTailT`,
  `Papers.arxiv_2107_03126.gcur_exists_qr_Y`,
  `Papers.arxiv_2107_03126.gcur_isUnit_qr_blocks`,
  `Papers.arxiv_2107_03126.gcur_qr_partition_identities`,
  `Papers.arxiv_2107_03126.gcur_qr_proj_residual_bounds`.
- **Right DEIM-GSVD spectral error bounds (``)**:
  `Papers.arxiv_2107_03126.gcur_pp4_general`,
  `Papers.arxiv_2107_03126.gcur_pp4_gsvd`.
- **Left DEIM-GSVD spectral error bounds (``)**:
  `Papers.arxiv_2107_03126.gcur_pp4b_gsvd`.
- **Orthogonal-projection error bounds (``)**:
  `Papers.arxiv_2107_03126.gcur_pp5_oblique_proj_identities`,
  `Papers.arxiv_2107_03126.gcur_pp5_orth_proj_bounds`.
- **GCUR spectral error bounds (``) and Algorithm 4.1 (`deimGCUR`)**:
  `Papers.arxiv_2107_03126.gcur_theorem1_error_bound`,
  `Papers.arxiv_2107_03126.gcur_theorem1_deimGCUR`,
  `Papers.arxiv_2107_03126.gcur_exists_deimGCUR_error_bound`,
  `Papers.arxiv_2107_03126.gcur_theorem1_error_bound_B`,
  `Papers.arxiv_2107_03126.gcur_theorem1_deimGCUR_B`,
  `Papers.arxiv_2107_03126.gcur_theorem1_intended_domain_witness`.

## Source correspondence

Corresponds to `gcur.tex` (`arXiv:2107.03126`), Section 4.3
(lines 485–603):
- QR decomposition of `Y` (`\eqref{eq:QR}`, `\eqref{eq:T_hat}`, lines 493–506, 523–537,
  551–553): `Papers.arxiv_2107_03126.gcurBlockTk`,
  `Papers.arxiv_2107_03126.gcurBlockT12`,
  `Papers.arxiv_2107_03126.gcurBlockT22`,
  `Papers.arxiv_2107_03126.gcurTailT`,
  `Papers.arxiv_2107_03126.gcur_exists_qr_Y`,
  `Papers.arxiv_2107_03126.gcur_isUnit_qr_blocks`,
  `Papers.arxiv_2107_03126.gcur_qr_partition_identities`,
  `Papers.arxiv_2107_03126.gcur_qr_proj_residual_bounds`.
- Proposition 4.5 (``, lines 508–537):
  `Papers.arxiv_2107_03126.gcur_pp4_general`,
  `Papers.arxiv_2107_03126.gcur_pp4_gsvd`.
- Proposition 4.6 (``, lines 542–554):
  `Papers.arxiv_2107_03126.gcur_pp4b_gsvd`.
- Proposition 4.7 (``, lines 557–584):
  `Papers.arxiv_2107_03126.gcur_pp5_oblique_proj_identities`,
  `Papers.arxiv_2107_03126.gcur_pp5_orth_proj_bounds`.
- Theorem 4.8 (``, lines 588–603):
  `Papers.arxiv_2107_03126.gcur_theorem1_error_bound`,
  `Papers.arxiv_2107_03126.gcur_theorem1_deimGCUR`,
  `Papers.arxiv_2107_03126.gcur_exists_deimGCUR_error_bound`,
  `Papers.arxiv_2107_03126.gcur_theorem1_error_bound_B`,
  `Papers.arxiv_2107_03126.gcur_theorem1_deimGCUR_B`,
  `Papers.arxiv_2107_03126.gcur_theorem1_intended_domain_witness`.

## Formalization Notes

- **`gcur.tex:505` (omitted transposes on `T_k` and `\widehat{T}`)**: the displayed expansion of
  `A` writes `U_k \Gamma_k T_k Q_k^{\mathsf{T}} + \widehat{U} \widehat{\Gamma} \widehat{T}
  Q^{\mathsf{T}}`, whereas `Y_k = Q_k T_k` and `\widehat{Y} = Q \widehat{T}` yield
  `Y_k^{\mathsf{T}} = T_k^{\mathsf{T}} Q_k^{\mathsf{T}}` and
  `\widehat{Y}^{\mathsf{T}} = \widehat{T}^{\mathsf{T}} Q^{\mathsf{T}}`; lines 526 and 551 carry the
  transposed factors `T_k^{\mathsf{T}}` and `\widehat{T}^{\mathsf{T}}`
  (`Papers.arxiv_2107_03126.gcur_qr_partition_identities`).
- **`gcur.tex:510, 513` (`` lower-bound discrepancy)**: in the general statement on
  line 510, `\psi_{\min}(A(I - Q_k Q_k^{\mathsf{T}}))` vanishes whenever `k \ge 1` because
  `A(I - Q_k Q_k^{\mathsf{T}})` has rank at most `n - k < n`; the nontrivial lower bound uses the
  `(n - k)`-th singular value `\psi_{n-k}(A(I - Q_k Q_k^{\mathsf{T}}))`
  (`Papers.arxiv_2107_03126.gcur_pp4_general`). In the GSVD specialization on line 513,
  `\psi_{\min}(\widehat{\Gamma} T_{22}^{\mathsf{T}})` is bounded below by the smallest trailing
  value `\gamma_n` rather than `\gamma_{k+1}`; the `\gamma_{k+1}` bound holds when `k + 1 = n`
  (`Papers.arxiv_2107_03126.gcur_pp4_gsvd`).
- **`gcur.tex:544` (`` lower-bound discrepancy)**: the left-side DEIM-GSVD lower bound
  likewise uses `\gamma_n` rather than `\gamma_{k+1}` when `k + 1 < n`, and for rectangular
  `m > n` the factor `\lVert (S^{\mathsf{T}} U_k)^{-1} \rVert_2` is replaced by
  `\lVert (I - \mathbb{S}) \widehat{U} \rVert_2`, collapsing to
  `\lVert (S^{\mathsf{T}} U_k)^{-1} \rVert_2` when `m = n`
  (`Papers.arxiv_2107_03126.gcur_pp4b_gsvd`).
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix
open scoped Matrix InnerProductSpace

/-! ### Private Helpers -/

section Helpers

private lemma isOrthonormalCols_iff_isUnitaryCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ} :
    Q.IsOrthonormalCols ↔ Q.IsUnitaryCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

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

private lemma tailCols_transpose_mul_prefixCols {p n k : ℕ} (hk : k ≤ n)
    {Q : Matrix (Fin p) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    (tailCols hk Q)ᵀ * leadingCols hk Q = 0 := by
  have ht := congrArg Matrix.transpose (prefixCols_transpose_mul_tailCols hk hQ)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht

private lemma prefixCols_mul_transpose_add_tailCols_mul_transpose {p n k : ℕ} (hk : k ≤ n)
    (Q : Matrix (Fin p) (Fin n) ℝ) :
    leadingCols hk Q * (leadingCols hk Q)ᵀ + tailCols hk Q * (tailCols hk Q)ᵀ = Q * Qᵀ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, leadingCols_apply, tailCols_apply]
  rw [← Equiv.sum_comp e (fun l ↦ Q i l * Q j l), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [show e (Sum.inl l) = Fin.castLE hk l from Fin.ext rfl]
  · rw [show e (Sum.inr l) = ⟨k + l.1, by omega⟩ from Fin.ext rfl]

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : IsUnit Q.det := by
    have h1 : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
    rw [Matrix.det_transpose] at h1
    exact Ne.isUnit (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  calc Q * Qᵀ = Q * Qᵀ * (Q * Q⁻¹) := by
        rw [Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
    _ = Q * (Qᵀ * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, Matrix.mul_nonsing_inv Q hdet]

private lemma prefixCols_mul_transpose_add_tailCols_mul_transpose_eq_one {m n k : ℕ}
    (hmn : m = n) (hk : k ≤ n) {Q : Matrix (Fin m) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    leadingCols hk Q * (leadingCols hk Q)ᵀ + tailCols hk Q * (tailCols hk Q)ᵀ = 1 := by
  subst hmn
  rw [prefixCols_mul_transpose_add_tailCols_mul_transpose hk Q]
  exact mul_transpose_eq_one_of_transpose_mul_eq_one (Matrix.isOrthonormalCols_iff.mp hQ)

private lemma isUpperTriangular_submatrix_strictMono {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperTriangular) {f : Fin k → Fin n} (hf : StrictMono f) :
    (T.submatrix f f).IsUpperTriangular := fun _ _ hji ↦ hT (hf hji)

private lemma isUnit_submatrix_of_isUpperTriangular {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperTriangular) (hT_unit : IsUnit T) {f : Fin k → Fin n} (hf : StrictMono f) :
    IsUnit (T.submatrix f f) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  rw [Matrix.det_of_isUpperTriangular hT] at hdet
  have hdiag : ∀ i : Fin n, T i i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp hdet.ne_zero i (Finset.mem_univ i)
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_submatrix_strictMono hT hf)]
  exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag (f i))

private lemma spectralNorm_diag_le_of_nonneg_le {k : ℕ} {d : Fin k → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ b) :
    spectralNorm (Matrix.diagonal d) ≤ b := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hd i).1]
  exact (hd i).2

private lemma spectralNorm_gammaTail_eq {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hkn : k < n) :
    spectralNorm (D.gammaTail hkn.le) = D.γ ⟨k, hkn⟩ := by
  have hne : NeZero (n - k) := ⟨by omega⟩
  have hanti : Antitone (fun i : Fin (n - k) ↦ D.γ ⟨k + i.1, by omega⟩) := fun a b hab ↦
    h.2.2.2.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) k))
  rw [VanLoanGSVD.gammaTail_def,
    spectralNorm_diagonal_of_antitone (fun i ↦ (h.2.2.2.1 _).1) hanti]
  rfl

private lemma spectralNorm_sigmaTail_eq {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hkn : k < n) :
    spectralNorm (D.sigmaTail hkn.le) =
      D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ := by
  open scoped Matrix.Norms.L2Operator in
  have hne : NeZero (n - k) := ⟨by omega⟩
  let i_max : Fin (n - k) := ⟨n - k - 1, by omega⟩
  have h_le : ∀ i : Fin (n - k),
      D.σ ⟨k + i.1, by omega⟩ ≤
        D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ := fun i ↦
    h.2.2.2.2.2.2.2.1 (Fin.mk_le_mk.mpr (by omega))
  refine le_antisymm ?_ ?_
  · rw [VanLoanGSVD.sigmaTail_def]
    exact spectralNorm_diag_le_of_nonneg_le (h.2.2.2.2.1 _).1 fun i ↦
      ⟨(h.2.2.2.2.1 _).1, h_le i⟩
  · rw [VanLoanGSVD.sigmaTail_def, spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    have hi : D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ =
        ‖D.σ ⟨k + i_max.1, by omega⟩‖ := by
      rw [Real.norm_of_nonneg (h.2.2.2.2.1 _).1]
      exact congrArg D.σ (Fin.ext (by simp [i_max]; omega))
    rw [hi]
    exact norm_le_pi_norm (fun i : Fin (n - k) ↦ D.σ ⟨k + i.1, by omega⟩) i_max

private lemma minSingularValue_gammaTail_eq {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hkn : k < n) :
    (D.gammaTail hkn.le).minSingularValue =
      D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ := by
  have hne : NeZero (n - k) := ⟨by omega⟩
  have hanti : Antitone (fun i : Fin (n - k) ↦ D.γ ⟨k + i.1, by omega⟩) := fun a b hab ↦
    h.2.2.2.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) k))
  rw [VanLoanGSVD.gammaTail_def,
    minSingularValue_diagonal_of_antitone (fun i ↦ (h.2.2.2.1 _).1) hanti]
  exact congrArg D.γ (Fin.ext (by simp; omega))

private lemma qr_submatrix_right_proj_eq {p n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin p) (Fin n) ℝ} {W : Matrix (Fin p) (Fin n) ℝ}
    {Y : Matrix (Fin n) (Fin n) ℝ} {D_k : Matrix (Fin k) (Fin k) ℝ}
    {D_tail : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hM : M = leadingCols hk W * D_k * (leadingCols hk Y)ᵀ +
      tailCols hk W * D_tail * (tailCols hk Y)ᵀ)
    {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols)
    (hYp : leadingCols hk Y = leadingCols hk Q * T.submatrix (Fin.castLE hk) (Fin.castLE hk))
    (hYt : tailCols hk Y =
      leadingCols hk Q * T.submatrix (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩) +
      tailCols hk Q *
        T.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)) :
    M * (1 - leadingCols hk Q * (leadingCols hk Q)ᵀ) =
      tailCols hk W * D_tail *
        (T.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩))ᵀ *
        (tailCols hk Q)ᵀ := by
  let Q_k := leadingCols hk Q
  let Q_hat := tailCols hk Q
  have hQk_gram : Q_kᵀ * Q_k = 1 := Matrix.isOrthonormalCols_iff.mp (hQ.leadingCols hk)
  have hQhat_k : Q_hatᵀ * Q_k = 0 := tailCols_transpose_mul_prefixCols hk hQ
  have hQk_proj : Q_kᵀ * (1 - Q_k * Q_kᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQk_gram, Matrix.one_mul, sub_self]
  have hQhat_proj : Q_hatᵀ * (1 - Q_k * Q_kᵀ) = Q_hatᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQhat_k, Matrix.zero_mul, sub_zero]
  have hYp_proj : (leadingCols hk Y)ᵀ * (1 - Q_k * Q_kᵀ) = 0 := by
    rw [hYp, Matrix.transpose_mul, Matrix.mul_assoc, hQk_proj, Matrix.mul_zero]
  have hYt_proj : (tailCols hk Y)ᵀ * (1 - Q_k * Q_kᵀ) =
      (T.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩))ᵀ * Q_hatᵀ := by
    rw [hYt, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_assoc _ Q_kᵀ, hQk_proj, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc _ Q_hatᵀ, hQhat_proj]
  rw [hM, Matrix.add_mul, Matrix.mul_assoc (leadingCols hk W * D_k), hYp_proj, Matrix.mul_zero,
    zero_add, Matrix.mul_assoc (tailCols hk W * D_tail), hYt_proj]
  dsimp only [Q_hat]
  simp only [Matrix.mul_assoc]

private lemma left_proj_sub_prefix_eq {p n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin p) (Fin n) ℝ} {W : Matrix (Fin p) (Fin n) ℝ} (hW : W.IsOrthonormalCols)
    {Y : Matrix (Fin n) (Fin n) ℝ} {D_k : Matrix (Fin k) (Fin k) ℝ}
    {D_tail : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hM : M = leadingCols hk W * D_k * (leadingCols hk Y)ᵀ +
      tailCols hk W * D_tail * (tailCols hk Y)ᵀ) :
    (1 - leadingCols hk W * (leadingCols hk W)ᵀ) * M =
      tailCols hk W * D_tail * (tailCols hk Y)ᵀ := by
  let W_k := leadingCols hk W
  let W_hat := tailCols hk W
  have hWk_gram : W_kᵀ * W_k = 1 := Matrix.isOrthonormalCols_iff.mp (hW.leadingCols hk)
  have hWk_hat : W_kᵀ * W_hat = 0 := prefixCols_transpose_mul_tailCols hk hW
  have h1 : (1 - W_k * W_kᵀ) * W_k = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hWk_gram, Matrix.mul_one, sub_self]
  have h2 : (1 - W_k * W_kᵀ) * W_hat = W_hat := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hWk_hat, Matrix.mul_zero, sub_zero]
  rw [hM, Matrix.mul_add]
  have t1 : (1 - W_k * W_kᵀ) * (W_k * D_k * (leadingCols hk Y)ᵀ) = 0 := by
    simp only [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have t2 : (1 - W_k * W_kᵀ) * (W_hat * D_tail * (tailCols hk Y)ᵀ) =
      W_hat * D_tail * (tailCols hk Y)ᵀ := by
    simp only [← Matrix.mul_assoc, h2]
  rw [t1, t2, zero_add]

private lemma deim_cur_proj_bounds_of_residuals {p n k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    (hkn : k < n) (M : Matrix (Fin p) (Fin n) ℝ)
    {W_k : Matrix (Fin p) (Fin k) ℝ} (hW : W_k.IsOrthonormalCols)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols)
    {p_idx : Fin k → Fin n} (hp : Function.Injective p_idx)
    {s_idx : Fin k → Fin p} (hs : Function.Injective s_idx)
    (hInvP : IsUnit (Q_kᵀ * deimSelectionMatrix p_idx))
    (hInvS : IsUnit ((deimSelectionMatrix s_idx)ᵀ * W_k))
    {b1 b2 : ℝ}
    (hb1 : spectralNorm (M * (1 - Q_k * Q_kᵀ)) ≤ b1)
    (hb2 : spectralNorm ((1 - W_k * W_kᵀ) * M) ≤ b2) :
    let P := deimSelectionMatrix p_idx
    let S := deimSelectionMatrix s_idx
    let C := M * P
    let R := Sᵀ * M
    spectralNorm ((1 - C * C.pinv) * M) ≤ b1 * spectralNorm (Q_kᵀ * P)⁻¹ ∧
      spectralNorm (M * (1 - R.pinv * R)) ≤ b2 * spectralNorm (Sᵀ * W_k)⁻¹ ∧
      spectralNorm (M - C * curMiddleMatrix M C R * R) ≤
        b1 * spectralNorm (Q_kᵀ * P)⁻¹ + b2 * spectralNorm (Sᵀ * W_k)⁻¹ := by
  intro P S C R
  have h1 : spectralNorm ((1 - C * C.pinv) * M) ≤ b1 * spectralNorm (Q_kᵀ * P)⁻¹ := by
    refine (spectralNorm_one_sub_mul_pinv_mul_le_sub_mul_deimProj M Q_k p_idx).trans ?_
    refine (spectralNorm_sub_mul_deimProj_transpose_le hk1 hkn M hQ hp hInvP).trans ?_
    exact mul_le_mul_of_nonneg_right hb1 (spectralNorm_nonneg _)
  have h2 : spectralNorm (M * (1 - R.pinv * R)) ≤ b2 * spectralNorm (Sᵀ * W_k)⁻¹ := by
    refine (spectralNorm_mul_one_sub_pinv_mul_le_sub_deimProj_mul M W_k s_idx).trans ?_
    refine (spectralNorm_sub_deimProj_mul_le hk1 hkp M hW hs hInvS).trans ?_
    exact mul_le_mul_of_nonneg_right hb2 (spectralNorm_nonneg _)
  exact ⟨h1, h2, (spectralNorm_sub_curMiddleMatrix_le M C R).trans (add_le_add h1 h2)⟩

end Helpers

/-! ### 1. Block QR Partition of `D.Y` -/

section BlockQR

/-- Leading `k × k` upper-triangular block `T_k` of a square matrix `T` for `hk : k ≤ n`. -/
def gcurBlockTk {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  T.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Definitional expansion of `gcurBlockTk`. -/
theorem gcurBlockTk_def {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    gcurBlockTk hk T = T.submatrix (Fin.castLE hk) (Fin.castLE hk) := by rfl

@[simp, grind =]
theorem gcurBlockTk_apply {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin k) :
    gcurBlockTk hk T i j = T (Fin.castLE hk i) (Fin.castLE hk j) := by rfl

@[simp, grind =]
theorem gcurBlockTk_zero {n k : ℕ} (hk : k ≤ n) :
    gcurBlockTk hk (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Upper-right `k × (n - k)` block `T_{12}` of a square matrix `T` for `hk : k ≤ n`. -/
def gcurBlockT12 {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  T.submatrix (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩)

/-- Definitional expansion of `gcurBlockT12`. -/
theorem gcurBlockT12_def {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    gcurBlockT12 hk T = T.submatrix (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩) := by rfl

@[simp, grind =]
theorem gcurBlockT12_apply {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin k) (j : Fin (n - k)) :
    gcurBlockT12 hk T i j = T (Fin.castLE hk i) ⟨k + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem gcurBlockT12_zero {n k : ℕ} (hk : k ≤ n) :
    gcurBlockT12 hk (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Trailing `(n - k) × (n - k)` upper-triangular block `T_{22}` of a square matrix `T` for
`hk : k ≤ n`. -/
def gcurBlockT22 {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  T.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)

/-- Definitional expansion of `gcurBlockT22`. -/
theorem gcurBlockT22_def {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    gcurBlockT22 hk T =
      T.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩) := by rfl

@[simp, grind =]
theorem gcurBlockT22_apply {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n - k)) :
    gcurBlockT22 hk T i j = T ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem gcurBlockT22_zero {n k : ℕ} (hk : k ≤ n) :
    gcurBlockT22 hk (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Trailing `n × (n - k)` column slice `\widehat{T}` of a square matrix `T` for `hk : k ≤ n`. -/
def gcurTailT {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin (n - k)) ℝ :=
  tailCols hk T

/-- Definitional expansion of `gcurTailT`. -/
theorem gcurTailT_def {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) :
    gcurTailT hk T = tailCols hk T := by rfl

@[simp, grind =]
theorem gcurTailT_apply {n k : ℕ} (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (j : Fin (n - k)) :
    gcurTailT hk T i j = T i ⟨k + j.1, by omega⟩ := by
  rw [gcurTailT_def, tailCols_apply]

@[simp, grind =]
theorem gcurTailT_zero {n k : ℕ} (hk : k ≤ n) :
    gcurTailT hk (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Existence of a positive-diagonal QR factorization `D.Y = Q * T` for any reduced Van Loan
GSVD `D` of `(A, B)`, with orthogonal `Q` and invertible upper-triangular `T`. -/
theorem gcur_exists_qr_Y {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    ∃ Q T : Matrix (Fin n) (Fin n) ℝ,
      Q.IsOrthonormalCols ∧ Q * Qᵀ = 1 ∧ T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧
        IsUnit T ∧ D.Y = Q * T := by
  obtain ⟨Q, T, hQ_unitary, hT_tri, _, hY_eq, hT_pos_imp⟩ :=
    exists_thin_qr_factorization (le_rfl : n ≤ n) D.Y
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_iff_isUnitaryCols.mpr hQ_unitary
  have hQQ : Q * Qᵀ = 1 :=
    mul_transpose_eq_one_of_transpose_mul_eq_one (Matrix.isOrthonormalCols_iff.mp hQ_orth)
  have hY_rank : D.Y.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_isUnit h.isUnit_Y),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hT_pos : ∀ i : Fin n, 0 < T i i := hT_pos_imp hY_rank
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hT_tri]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hT_pos i).ne')
  exact ⟨Q, T, hQ_orth, hQQ, hT_tri, hT_pos, hT_unit, hY_eq⟩

/-- Whenever `T` is upper triangular and invertible, both diagonal blocks `gcurBlockTk hk T` and
`gcurBlockT22 hk T` are invertible for every `hk : k ≤ n`. -/
theorem gcur_isUnit_qr_blocks {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperTriangular) (hT_unit : IsUnit T) (hk : k ≤ n) :
    IsUnit (gcurBlockTk hk T) ∧ IsUnit (gcurBlockT22 hk T) := by
  refine ⟨?_, ?_⟩
  · rw [gcurBlockTk_def]
    exact isUnit_submatrix_of_isUpperTriangular hT hT_unit fun _ _ hab ↦ hab
  · rw [gcurBlockT22_def]
    exact isUnit_submatrix_of_isUpperTriangular hT hT_unit fun a b hab ↦
      Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) k)

/-- Block QR partition identities for `D.Y = Q * T`, the split GSVD expansion of `A`, the
orthogonal complement projections `A * (1 - Q_k * Q_kᵀ)` and `(1 - U_k * U_kᵀ) * A`, and the
spectral/singular-value comparisons between `T_{22}`, `\widehat{T}`, and `\widehat{Y}`. -/
theorem gcur_qr_partition_identities {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hk : k ≤ n) {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols)
    (hT : T.IsUpperTriangular) (hY : D.Y = Q * T) :
    leadingCols hk D.Y = leadingCols hk Q * gcurBlockTk hk T ∧
      tailCols hk D.Y = Q * gcurTailT hk T ∧
      tailCols hk D.Y =
        leadingCols hk Q * gcurBlockT12 hk T + tailCols hk Q * gcurBlockT22 hk T ∧
      A = leadingCols hk D.U * D.gammaPrefix hk * (gcurBlockTk hk T)ᵀ * (leadingCols hk Q)ᵀ +
        tailCols hk D.U * D.gammaTail hk * (gcurTailT hk T)ᵀ * Qᵀ ∧
      A * (1 - leadingCols hk Q * (leadingCols hk Q)ᵀ) =
        tailCols hk D.U * D.gammaTail hk * (gcurBlockT22 hk T)ᵀ * (tailCols hk Q)ᵀ ∧
      (1 - leadingCols hk D.U * (leadingCols hk D.U)ᵀ) * A = A - D.truncApproxA hk ∧
      (1 - leadingCols hk D.U * (leadingCols hk D.U)ᵀ) * A =
        tailCols hk D.U * D.gammaTail hk * (gcurTailT hk T)ᵀ * Qᵀ ∧
      spectralNorm (gcurBlockT22 hk T) ≤ spectralNorm (gcurTailT hk T) ∧
      spectralNorm (gcurTailT hk T) = spectralNorm (tailCols hk D.Y) ∧
      (gcurTailT hk T).minSingularValue = (tailCols hk D.Y).minSingularValue := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hYp : leadingCols hk D.Y = leadingCols hk Q * gcurBlockTk hk T := by
    ext i j
    rw [leadingCols_apply, hY, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp e (fun l ↦ Q i l * T l (Fin.castLE hk j)), Fintype.sum_sum_type]
    have hzero : ∑ b : Fin (n - k), Q i (e (Sum.inr b)) *
        T (e (Sum.inr b)) (Fin.castLE hk j) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hlt : Fin.castLE hk j < e (Sum.inr b) := by
        change j.1 < k + b.1
        omega
      have hzero_entry : T (e (Sum.inr b)) (Fin.castLE hk j) = 0 := hT hlt
      rw [hzero_entry, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show e (Sum.inl a) = Fin.castLE hk a from Fin.ext rfl, leadingCols_apply,
      gcurBlockTk_apply]
  have hYt1 : tailCols hk D.Y = Q * gcurTailT hk T := by
    ext i j
    rw [tailCols_apply, hY, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [gcurTailT_apply]
  have hYt2 : tailCols hk D.Y =
      leadingCols hk Q * gcurBlockT12 hk T + tailCols hk Q * gcurBlockT22 hk T := by
    ext i j
    rw [tailCols_apply, hY, Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp e (fun l ↦ Q i l * T l ⟨k + j.1, by omega⟩), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      (Finset.sum_congr rfl fun b _ ↦ ?_)
    · rw [show e (Sum.inl a) = Fin.castLE hk a from Fin.ext rfl, leadingCols_apply,
        gcurBlockT12_apply]
    · rw [show e (Sum.inr b) = ⟨k + b.1, by omega⟩ from Fin.ext rfl, tailCols_apply,
        gcurBlockT22_apply]
  have hA_split : A = leadingCols hk D.U * D.gammaPrefix hk * (leadingCols hk D.Y)ᵀ +
      tailCols hk D.U * D.gammaTail hk * (tailCols hk D.Y)ᵀ := by
    have hsub := h.sub_truncApproxA_eq hk
    rw [VanLoanGSVD.truncApproxA_def] at hsub
    exact sub_eq_iff_eq_add'.mp hsub
  have hA_qr : A = leadingCols hk D.U * D.gammaPrefix hk * (gcurBlockTk hk T)ᵀ *
        (leadingCols hk Q)ᵀ +
      tailCols hk D.U * D.gammaTail hk * (gcurTailT hk T)ᵀ * Qᵀ := by
    conv_lhs => rw [hA_split, hYp, hYt1, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hAR : A * (1 - leadingCols hk Q * (leadingCols hk Q)ᵀ) =
      tailCols hk D.U * D.gammaTail hk * (gcurBlockT22 hk T)ᵀ * (tailCols hk Q)ᵀ :=
    qr_submatrix_right_proj_eq hk hA_split hQ hYp hYt2
  have hLA1 : (1 - leadingCols hk D.U * (leadingCols hk D.U)ᵀ) * A = A - D.truncApproxA hk := by
    rw [left_proj_sub_prefix_eq hk h.1 hA_split, h.sub_truncApproxA_eq hk]
  have hLA2 : (1 - leadingCols hk D.U * (leadingCols hk D.U)ᵀ) * A =
      tailCols hk D.U * D.gammaTail hk * (gcurTailT hk T)ᵀ * Qᵀ := by
    rw [left_proj_sub_prefix_eq hk h.1 hA_split, hYt1, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hT22_le : spectralNorm (gcurBlockT22 hk T) ≤ spectralNorm (gcurTailT hk T) := by
    open scoped Matrix.Norms.L2Operator in
    have hsub : gcurBlockT22 hk T =
        (gcurTailT hk T).submatrix (fun i : Fin (n - k) ↦ ⟨k + i.1, by omega⟩) id := by
      ext i j; simp
    rw [hsub, spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]
    exact l2_opNorm_submatrix_le (gcurTailT hk T) (fun _ _ hab ↦
      Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; omega)) Function.injective_id
  have hThat_norm : spectralNorm (gcurTailT hk T) = spectralNorm (tailCols hk D.Y) := by
    rw [hYt1, hQ.spectralNorm_mul_left]
  have hThat_min : (gcurTailT hk T).minSingularValue = (tailCols hk D.Y).minSingularValue := by
    rw [minSingularValue_eq_singularValue, minSingularValue_eq_singularValue, hYt1,
      hQ.singularValue_mul_left]
  exact ⟨hYp, hYt1, hYt2, hA_qr, hAR, hLA1, hLA2, hT22_le, hThat_norm, hThat_min⟩

/-- Two-sided spectral bounds on the orthogonal-complement residuals `A * (1 - Q_k * Q_kᵀ)` and
`(1 - U_k * U_kᵀ) * A` in terms of `D.γ ⟨k, hkn⟩`, `T_{22}`, and `\widehat{T}`. -/
theorem gcur_qr_proj_residual_bounds {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols)
    (hT : T.IsUpperTriangular) (hY : D.Y = Q * T) :
    (D.γ ⟨k, hkn⟩ * (gcurBlockT22 hkn.le T).minSingularValue ≤
        spectralNorm (A * (1 - leadingCols hkn.le Q * (leadingCols hkn.le Q)ᵀ)) ∧
      spectralNorm (A * (1 - leadingCols hkn.le Q * (leadingCols hkn.le Q)ᵀ)) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T)) ∧
    (D.γ ⟨k, hkn⟩ * (gcurTailT hkn.le T).minSingularValue ≤
        spectralNorm ((1 - leadingCols hkn.le D.U * (leadingCols hkn.le D.U)ᵀ) * A) ∧
      spectralNorm ((1 - leadingCols hkn.le D.U * (leadingCols hkn.le D.U)ᵀ) * A) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T)) := by
  obtain ⟨-, -, -, -, hAR, hLA1, -, -, hThat_norm, hThat_min⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  have hgam_norm : spectralNorm (D.gammaTail hkn.le) = D.γ ⟨k, hkn⟩ :=
    spectralNorm_gammaTail_eq h hkn
  have hAR_norm : spectralNorm (A * (1 - leadingCols hkn.le Q * (leadingCols hkn.le Q)ᵀ)) =
      spectralNorm (D.gammaTail hkn.le * (gcurBlockT22 hkn.le T)ᵀ) := by
    rw [hAR, (hQ.tailCols hkn.le).spectralNorm_mul_transpose_right, Matrix.mul_assoc,
      (h.1.tailCols hkn.le).spectralNorm_mul_left]
  have hAR_low : D.γ ⟨k, hkn⟩ * (gcurBlockT22 hkn.le T).minSingularValue ≤
      spectralNorm (A * (1 - leadingCols hkn.le Q * (leadingCols hkn.le Q)ᵀ)) := by
    rw [hAR_norm, ← hgam_norm]
    simpa only [Matrix.transpose_transpose] using
      spectralNorm_mul_transpose_minSingularValue_le (D.gammaTail hkn.le) (gcurBlockT22 hkn.le T)ᵀ
  have hAR_up : spectralNorm (A * (1 - leadingCols hkn.le Q * (leadingCols hkn.le Q)ᵀ)) ≤
      D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T) := by
    rw [hAR_norm, ← hgam_norm, ← spectralNorm_transpose (gcurBlockT22 hkn.le T)]
    exact spectralNorm_mul_le (D.gammaTail hkn.le) (gcurBlockT22 hkn.le T)ᵀ
  have hLA_low : D.γ ⟨k, hkn⟩ * (gcurTailT hkn.le T).minSingularValue ≤
      spectralNorm ((1 - leadingCols hkn.le D.U * (leadingCols hkn.le D.U)ᵀ) * A) := by
    rw [hLA1, hThat_min]
    exact h.gamma_mul_minSingularValue_tailColsY_le_spectralNorm_sub hkn
  have hLA_up : spectralNorm ((1 - leadingCols hkn.le D.U * (leadingCols hkn.le D.U)ᵀ) * A) ≤
      D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T) := by
    rw [hLA1, hThat_norm]
    exact h.spectralNorm_sub_le_gamma_mul_spectralNorm_tailColsY hkn
  exact ⟨⟨hAR_low, hAR_up⟩, ⟨hLA_low, hLA_up⟩⟩

end BlockQR

/-! ### 2. Right DEIM-GSVD Error Bounds (``) -/

section RightDeimBounds

/-- General right DEIM interpolatory projection spectral sandwich for any orthonormal-column
basis `Q_k` and invertible `Q_kᵀ * P`, including both the domain-minimum singular value lower
bound and the sharp `(n - k)`-th singular value lower bound. -/
theorem gcur_pp4_general {m n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {Q_k : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Q_k.IsOrthonormalCols) {p : Fin k → Fin n} (hp : Function.Injective p)
    (hInv : IsUnit (Q_kᵀ * deimSelectionMatrix p)) :
    let P := deimSelectionMatrix p
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    (A * (1 - Q_k * Q_kᵀ)).minSingularValue * spectralNorm (Q_kᵀ * P)⁻¹ ≤
        spectralNorm (A - A * ℙ) ∧
      (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) * spectralNorm (Q_kᵀ * P)⁻¹ ≤
        spectralNorm (A - A * ℙ) ∧
      spectralNorm (A - A * ℙ) ≤
        spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * P)⁻¹ := by
  intro P ℙ
  have hsharp : (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) * spectralNorm (Q_kᵀ * P)⁻¹ ≤
      spectralNorm (A - A * ℙ) :=
    singularValue_mul_spectralNorm_inv_le_spectralNorm_sub_mul_deimProj hk1 hkn A hQ hp hInv
  have hmin_le : (A * (1 - Q_k * Q_kᵀ)).minSingularValue ≤
      (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) := by
    rw [minSingularValue_eq_singularValue, Fintype.card_fin]
    exact singularValue_antitone _ (by omega)
  have hmin : (A * (1 - Q_k * Q_kᵀ)).minSingularValue * spectralNorm (Q_kᵀ * P)⁻¹ ≤
      spectralNorm (A - A * ℙ) :=
    (mul_le_mul_of_nonneg_right hmin_le (spectralNorm_nonneg _)).trans hsharp
  have hup : spectralNorm (A - A * ℙ) ≤
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * P)⁻¹ :=
    spectralNorm_sub_mul_deimProj_transpose_le hk1 hkn A hQ hp hInv
  exact ⟨hmin, hsharp, hup⟩

/-- GSVD-specialized right DEIM interpolatory projection spectral bounds: unconditional upper
bound in terms of `D.γ ⟨k, hkn⟩ * spectralNorm T_{22}`, repaired lower bound with `γ_n`, and
the exact `γ_{k+1}` lower bound when `k + 1 = n`. -/
theorem gcur_pp4_gsvd {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hk1 : 1 ≤ k) (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular) (hY : D.Y = Q * T)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    (hInv : IsUnit ((leadingCols hkn.le Q)ᵀ * deimSelectionMatrix p)) :
    let Q_k := leadingCols hkn.le Q
    let P := deimSelectionMatrix p
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
        (gcurBlockT22 hkn.le T).minSingularValue * spectralNorm (Q_kᵀ * P)⁻¹ ≤
        spectralNorm (A - A * ℙ) ∧
      (k + 1 = n →
        D.γ ⟨k, hkn⟩ * (gcurBlockT22 hkn.le T).minSingularValue *
          spectralNorm (Q_kᵀ * P)⁻¹ ≤ spectralNorm (A - A * ℙ)) ∧
      spectralNorm (A - A * ℙ) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T) * spectralNorm (Q_kᵀ * P)⁻¹ := by
  intro Q_k P ℙ
  obtain ⟨-, -, -, -, hAR, -, -, -, -, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  obtain ⟨⟨-, hAR_up⟩, -⟩ := gcur_qr_proj_residual_bounds h hkn hQ hT hY
  obtain ⟨-, hsharp, hup⟩ := gcur_pp4_general hk1 hkn A (hQ.leadingCols hkn.le) hp hInv
  have hsv_eq : (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) =
      (D.gammaTail hkn.le * (gcurBlockT22 hkn.le T)ᵀ).singularValue (n - k - 1) := by
    rw [hAR, (hQ.tailCols hkn.le).singularValue_mul_transpose_right, Matrix.mul_assoc,
      (h.1.tailCols hkn.le).singularValue_mul_left]
  have hT22_sv : ((gcurBlockT22 hkn.le T)ᵀ).singularValue (n - k - 1) =
      (gcurBlockT22 hkn.le T).minSingularValue := by
    rw [singularValue_transpose, minSingularValue_eq_singularValue, Fintype.card_fin]
  have hlow_sv : D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
      (gcurBlockT22 hkn.le T).minSingularValue ≤
      (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) := by
    rw [hsv_eq, ← minSingularValue_gammaTail_eq h hkn, ← hT22_sv]
    exact minSingularValue_mul_le_singularValue_mul (D.gammaTail hkn.le)
      (gcurBlockT22 hkn.le T)ᵀ (n - k - 1)
  have hlow : D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
      (gcurBlockT22 hkn.le T).minSingularValue * spectralNorm (Q_kᵀ * P)⁻¹ ≤
      spectralNorm (A - A * ℙ) :=
    (mul_le_mul_of_nonneg_right hlow_sv (spectralNorm_nonneg _)).trans hsharp
  have hlast : k + 1 = n →
      D.γ ⟨k, hkn⟩ * (gcurBlockT22 hkn.le T).minSingularValue * spectralNorm (Q_kᵀ * P)⁻¹ ≤
        spectralNorm (A - A * ℙ) := fun hkn1 ↦ by
    have hidx : (⟨k, hkn⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hlow
  have hbound_up : spectralNorm (A - A * ℙ) ≤
      D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T) * spectralNorm (Q_kᵀ * P)⁻¹ :=
    hup.trans (mul_le_mul_of_nonneg_right hAR_up (spectralNorm_nonneg _))
  exact ⟨hlow, hlast, hbound_up⟩

end RightDeimBounds

/-! ### 3. Left DEIM-GSVD Error Bounds (``) -/

section LeftDeimBounds

/-- GSVD-specialized left DEIM interpolatory projection spectral bounds: unconditional upper bound
in terms of `D.γ ⟨k, hkn⟩ * spectralNorm \widehat{T}`, general rectangular lower bound using
`spectralNorm ((1 - 𝕊) * \widehat{U})`, and sharp square (`m = n`) lower bounds with
`spectralNorm (Sᵀ * U_k)⁻¹`. -/
theorem gcur_pp4b_gsvd {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hnm : n ≤ m) (hk1 : 1 ≤ k) (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular) (hY : D.Y = Q * T)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    (hInv : IsUnit ((deimSelectionMatrix s)ᵀ * leadingCols hkn.le D.U)) :
    let U_k := leadingCols hkn.le D.U
    let S := deimSelectionMatrix s
    let 𝕊 := deimProj U_k S
    D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
        (gcurTailT hkn.le T).minSingularValue *
        spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U) ≤
        spectralNorm (A - 𝕊 * A) ∧
      (m = n →
        D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
          (gcurTailT hkn.le T).minSingularValue * spectralNorm (Sᵀ * U_k)⁻¹ ≤
          spectralNorm (A - 𝕊 * A)) ∧
      (m = n ∧ k + 1 = n →
        D.γ ⟨k, hkn⟩ * (gcurTailT hkn.le T).minSingularValue * spectralNorm (Sᵀ * U_k)⁻¹ ≤
          spectralNorm (A - 𝕊 * A)) ∧
      spectralNorm (A - 𝕊 * A) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T) * spectralNorm (Sᵀ * U_k)⁻¹ := by
  intro U_k S 𝕊
  have hkm : k < m := lt_of_lt_of_le hkn hnm
  obtain ⟨-, hYt1, -, -, -, -, -, -, -, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  obtain ⟨-, ⟨-, hLA_up⟩⟩ := gcur_qr_proj_residual_bounds h hkn hQ hT hY
  have hkill : (1 - 𝕊) * U_k = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, deimProj_mul_left hInv, sub_self]
  have hA_split : A = D.truncApproxA hkn.le +
      tailCols hkn.le D.U * D.gammaTail hkn.le * (tailCols hkn.le D.Y)ᵀ :=
    eq_add_of_sub_eq' (h.sub_truncApproxA_eq hkn.le)
  have htrunc_kill : (1 - 𝕊) * D.truncApproxA hkn.le = 0 := by
    rw [VanLoanGSVD.truncApproxA_def, ← Matrix.mul_assoc (1 - 𝕊), ← Matrix.mul_assoc (1 - 𝕊)]
    change ((1 - 𝕊) * U_k) * D.gammaPrefix hkn.le * (leadingCols hkn.le D.Y)ᵀ = 0
    rw [hkill, Matrix.zero_mul, Matrix.zero_mul]
  let R_tail : Matrix (Fin (n - k)) (Fin n) ℝ := D.gammaTail hkn.le * (tailCols hkn.le D.Y)ᵀ
  have hres_fac : A - 𝕊 * A = ((1 - 𝕊) * tailCols hkn.le D.U) * R_tail := by
    calc A - 𝕊 * A = (1 - 𝕊) * A := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (1 - 𝕊) * D.truncApproxA hkn.le +
            (1 - 𝕊) * (tailCols hkn.le D.U * (D.gammaTail hkn.le * (tailCols hkn.le D.Y)ᵀ)) := by
          conv_lhs => rw [hA_split, Matrix.mul_add, Matrix.mul_assoc (tailCols hkn.le D.U)]
      _ = ((1 - 𝕊) * tailCols hkn.le D.U) * R_tail := by
          rw [htrunc_kill, zero_add, Matrix.mul_assoc]
  have hR_tail_min : D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
      (gcurTailT hkn.le T).minSingularValue ≤ R_tailᵀ.minSingularValue := by
    have hR_eq : R_tail = (D.gammaTail hkn.le * (gcurTailT hkn.le T)ᵀ) * Qᵀ := by
      dsimp only [R_tail]
      rw [hYt1, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsv_R : R_tailᵀ.minSingularValue =
        (D.gammaTail hkn.le * (gcurTailT hkn.le T)ᵀ).singularValue (n - k - 1) := by
      rw [minSingularValue_eq_singularValue, Fintype.card_fin, singularValue_transpose,
        hR_eq, hQ.singularValue_mul_transpose_right]
    have hThat_sv : ((gcurTailT hkn.le T)ᵀ).singularValue (n - k - 1) =
        (gcurTailT hkn.le T).minSingularValue := by
      rw [singularValue_transpose, minSingularValue_eq_singularValue, Fintype.card_fin]
    rw [hsv_R, ← minSingularValue_gammaTail_eq h hkn, ← hThat_sv]
    exact minSingularValue_mul_le_singularValue_mul (D.gammaTail hkn.le)
      (gcurTailT hkn.le T)ᵀ (n - k - 1)
  have hlow : D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
      (gcurTailT hkn.le T).minSingularValue *
      spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U) ≤ spectralNorm (A - 𝕊 * A) := by
    calc D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
          (gcurTailT hkn.le T).minSingularValue *
          spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U)
        = spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U) *
            (D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
              (gcurTailT hkn.le T).minSingularValue) := by ring
      _ ≤ spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U) * R_tailᵀ.minSingularValue :=
          mul_le_mul_of_nonneg_left hR_tail_min (spectralNorm_nonneg _)
      _ ≤ spectralNorm (((1 - 𝕊) * tailCols hkn.le D.U) * R_tail) :=
          spectralNorm_mul_transpose_minSingularValue_le _ _
      _ = spectralNorm (A - 𝕊 * A) := by rw [← hres_fac]
  have hsq : m = n →
      D.γ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ *
        (gcurTailT hkn.le T).minSingularValue * spectralNorm (Sᵀ * U_k)⁻¹ ≤
        spectralNorm (A - 𝕊 * A) := fun hmn ↦ by
    have hsum := prefixCols_mul_transpose_add_tailCols_mul_transpose_eq_one hmn hkn.le h.1
    have hcompl : spectralNorm ((1 - 𝕊) * tailCols hkn.le D.U) =
        spectralNorm (Sᵀ * U_k)⁻¹ :=
      spectralNorm_one_sub_deimProj_mul_compl_eq hk1 hkm (h.1.leadingCols hkn.le) hs
        hInv (h.1.tailCols hkn.le) hsum
    simpa only [← hcompl] using hlow
  have hlast : m = n ∧ k + 1 = n →
      D.γ ⟨k, hkn⟩ * (gcurTailT hkn.le T).minSingularValue * spectralNorm (Sᵀ * U_k)⁻¹ ≤
        spectralNorm (A - 𝕊 * A) := fun ⟨hmn, hkn1⟩ ↦ by
    have hidx : (⟨k, hkn⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hsq hmn
  have hup : spectralNorm (A - 𝕊 * A) ≤
      D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T) * spectralNorm (Sᵀ * U_k)⁻¹ :=
    (spectralNorm_sub_deimProj_mul_le hk1 hkm A (h.1.leadingCols hkn.le) hs hInv).trans
      (mul_le_mul_of_nonneg_right hLA_up (spectralNorm_nonneg _))
  exact ⟨hlow, hsq, hlast, hup⟩

end LeftDeimBounds

/-! ### 4. Orthogonal-Projection Bounds (``) -/

section OrthProjBounds

/-- Oblique-projector algebraic identities relating orthogonal projections `C * C.pinv * A` and
`A * R.pinv * R` to the oblique projectors `\Pi_P`, `\Pi_S`, `\mathbb{P}`, and `\mathbb{S}`
when `C = A * P` has full column rank and `R = Sᵀ * A` has full row rank. -/
theorem gcur_pp5_oblique_proj_identities {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Q_k : Matrix (Fin n) (Fin k) ℝ)
    (U_k : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin n) (Fin k) ℝ)
    (S : Matrix (Fin m) (Fin k) ℝ)
    (hC : Function.Injective (A * P).mulVec)
    (hR : Function.Injective (Sᵀ * A).vecMul)
    (hInvP : IsUnit (Q_kᵀ * P)) (hInvS : IsUnit (Sᵀ * U_k)) :
    let C := A * P
    let R := Sᵀ * A
    let piP := P * (Pᵀ * (Aᵀ * A) * P)⁻¹ * Pᵀ * (Aᵀ * A)
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    let piS := (A * Aᵀ) * S * (Sᵀ * (A * Aᵀ) * S)⁻¹ * Sᵀ
    let 𝕊 := deimProj U_k S
    C * C.pinv * A = A * piP ∧
      piP * ℙ = ℙ ∧
      ℙ * ℙ = ℙ ∧
      (1 - C * C.pinv) * A = (1 - C * C.pinv) * (A - A * ℙ) ∧
      A * R.pinv * R = piS * A ∧
      𝕊 * piS = 𝕊 ∧
      𝕊 * 𝕊 = 𝕊 ∧
      A * (1 - R.pinv * R) = (A - 𝕊 * A) * (1 - R.pinv * R) := by
  intro C R piP ℙ piS 𝕊
  have hCtC_eq : Cᵀ * C = Pᵀ * (Aᵀ * A) * P := by
    simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hCtC_unit : IsUnit (Pᵀ * (Aᵀ * A) * P) := by
    rw [← hCtC_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective C).mpr hC
  have hRRt_eq : R * Rᵀ = Sᵀ * (A * Aᵀ) * S := by
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hRRt_unit : IsUnit (Sᵀ * (A * Aᵀ) * S) := by
    rw [← hRRt_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mpr hR
  have hC_pinv : C.pinv = (Pᵀ * (Aᵀ * A) * P)⁻¹ * Pᵀ * Aᵀ := by
    rw [pinv_eq_of_mulVec_injective hC, conjTranspose_eq_transpose_of_trivial, hCtC_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hR_pinv : R.pinv = Aᵀ * S * (Sᵀ * (A * Aᵀ) * S)⁻¹ := by
    rw [pinv_eq_of_vecMul_injective hR, conjTranspose_eq_transpose_of_trivial, hRRt_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hCCpA : C * C.pinv * A = A * piP := by
    rw [hC_pinv]
    simp only [C, piP, Matrix.mul_assoc]
  have hPiP_P : piP * P = P := by
    dsimp only [piP]
    calc P * (Pᵀ * (Aᵀ * A) * P)⁻¹ * Pᵀ * (Aᵀ * A) * P
        = P * ((Pᵀ * (Aᵀ * A) * P)⁻¹ * (Pᵀ * (Aᵀ * A) * P)) := by
          simp only [Matrix.mul_assoc]
      _ = P := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCtC_unit),
            Matrix.mul_one]
  have hPiP_bbP : piP * ℙ = ℙ := by
    calc piP * ℙ = (piP * P) * ((Q_kᵀ * P)⁻¹ * Q_kᵀ) := by
          simp only [ℙ, Matrix.mul_assoc]
      _ = ℙ := by rw [hPiP_P]; simp only [ℙ, Matrix.mul_assoc]
  have hbbP_idem : ℙ * ℙ = ℙ := by
    calc ℙ * ℙ = P * ((Q_kᵀ * P)⁻¹ * (Q_kᵀ * P)) * (Q_kᵀ * P)⁻¹ * Q_kᵀ := by
          simp only [ℙ, Matrix.mul_assoc]
      _ = ℙ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInvP),
            Matrix.mul_one]
  have hC_sub : (1 - C * C.pinv) * A = (1 - C * C.pinv) * (A - A * ℙ) := by
    have hdiff : (1 - C * C.pinv) * A = A * (1 - piP) := by
      rw [Matrix.sub_mul, Matrix.one_mul, hCCpA, Matrix.mul_sub, Matrix.mul_one]
    have hkill : (1 - piP) * ℙ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPiP_bbP, sub_self]
    calc (1 - C * C.pinv) * A = A * (1 - piP) := hdiff
      _ = A * ((1 - piP) * (1 - ℙ)) := by
          rw [Matrix.mul_sub (1 - piP), Matrix.mul_one, hkill, sub_zero]
      _ = ((1 - C * C.pinv) * A) * (1 - ℙ) := by rw [← Matrix.mul_assoc A, ← hdiff]
      _ = (1 - C * C.pinv) * (A - A * ℙ) := by
          rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  have hARpR : A * R.pinv * R = piS * A := by
    rw [hR_pinv]
    simp only [R, piS, Matrix.mul_assoc]
  have hSt_PiS : Sᵀ * piS = Sᵀ := by
    dsimp only [piS]
    calc Sᵀ * (A * Aᵀ * S * (Sᵀ * (A * Aᵀ) * S)⁻¹ * Sᵀ)
        = ((Sᵀ * (A * Aᵀ) * S) * (Sᵀ * (A * Aᵀ) * S)⁻¹) * Sᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Sᵀ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRRt_unit),
            Matrix.one_mul]
  have hbbS_PiS : 𝕊 * piS = 𝕊 := by
    calc 𝕊 * piS = U_k * (Sᵀ * U_k)⁻¹ * (Sᵀ * piS) := by
          simp only [𝕊, deimProj_def, Matrix.mul_assoc]
      _ = 𝕊 := by dsimp only [𝕊]; rw [hSt_PiS, deimProj_def]
  have hbbS_idem : 𝕊 * 𝕊 = 𝕊 := deimProj_mul_self hInvS
  have hR_sub : A * (1 - R.pinv * R) = (A - 𝕊 * A) * (1 - R.pinv * R) := by
    have hdiff : A * (1 - R.pinv * R) = (1 - piS) * A := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc A, hARpR, Matrix.sub_mul,
        Matrix.one_mul]
    have hkill : 𝕊 * (1 - piS) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hbbS_PiS, sub_self]
    calc A * (1 - R.pinv * R) = (1 - piS) * A := hdiff
      _ = ((1 - 𝕊) * (1 - piS)) * A := by
          rw [Matrix.sub_mul 1 𝕊 (1 - piS), Matrix.one_mul, hkill, sub_zero]
      _ = (1 - 𝕊) * (A * (1 - R.pinv * R)) := by rw [Matrix.mul_assoc, hdiff]
      _ = (A - 𝕊 * A) * (1 - R.pinv * R) := by
          rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
  exact ⟨hCCpA, hPiP_bbP, hbbP_idem, hC_sub, hARpR, hbbS_PiS, hbbS_idem, hR_sub⟩

/-- Spectral error bounds for the orthogonal projections onto the selected column space `C = A * P`
and row space `R = Sᵀ * A`. -/
theorem gcur_pp5_orth_proj_bounds {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hnm : n ≤ m) (hk1 : 1 ≤ k) (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular) (hY : D.Y = Q * T)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    (hInvP : IsUnit ((leadingCols hkn.le Q)ᵀ * deimSelectionMatrix p))
    (hInvS : IsUnit ((deimSelectionMatrix s)ᵀ * leadingCols hkn.le D.U)) :
    let P := deimSelectionMatrix p
    let S := deimSelectionMatrix s
    let C := A * P
    let R := Sᵀ * A
    let Q_k := leadingCols hkn.le Q
    let U_k := leadingCols hkn.le D.U
    spectralNorm ((1 - C * C.pinv) * A) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T) * spectralNorm (Q_kᵀ * P)⁻¹ ∧
      spectralNorm (A * (1 - R.pinv * R)) ≤
        D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T) * spectralNorm (Sᵀ * U_k)⁻¹ := by
  intro P S C R Q_k U_k
  obtain ⟨⟨-, hAR_up⟩, ⟨-, hLA_up⟩⟩ := gcur_qr_proj_residual_bounds h hkn hQ hT hY
  obtain ⟨h1, h2, -⟩ := deim_cur_proj_bounds_of_residuals hk1 (lt_of_lt_of_le hkn hnm) hkn A
    (h.1.leadingCols hkn.le) (hQ.leadingCols hkn.le) hp hs hInvP hInvS hAR_up hLA_up
  exact ⟨h1, h2⟩

end OrthProjBounds

/-! ### 5. GCUR Spectral Error Bounds (``) and Algorithm 4.1 (`deimGCUR`) -/

section TheoremOne

/-- General GSVD-based spectral error bound for any GCUR approximation `C * M * R` with
`C = A * P`, `R = Sᵀ * A`, and `M = curMiddleMatrix A C R`. -/
theorem gcur_theorem1_error_bound {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hnm : n ≤ m) (hk1 : 1 ≤ k) (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular) (hY : D.Y = Q * T)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    (hInvP : IsUnit ((leadingCols hkn.le Q)ᵀ * deimSelectionMatrix p))
    (hInvS : IsUnit ((deimSelectionMatrix s)ᵀ * leadingCols hkn.le D.U)) :
    let P := deimSelectionMatrix p
    let S := deimSelectionMatrix s
    let C := A * P
    let R := Sᵀ * A
    let M := curMiddleMatrix A C R
    let Q_k := leadingCols hkn.le Q
    let U_k := leadingCols hkn.le D.U
    let η_p := spectralNorm (Q_kᵀ * P)⁻¹
    let η_s := spectralNorm (Sᵀ * U_k)⁻¹
    spectralNorm (A - C * M * R) ≤
        D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ∧
      D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ≤
        D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (gcurTailT hkn.le T) := by
  intro P S C R M Q_k U_k η_p η_s
  obtain ⟨-, -, -, -, -, -, -, hT22_le, -, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  obtain ⟨h1, h2⟩ :=
    gcur_pp5_orth_proj_bounds h hnm hk1 hkn hQ hT hY hp hs hInvP hInvS
  have hcur : spectralNorm (A - C * M * R) ≤
      D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
        η_s * spectralNorm (gcurTailT hkn.le T)) := by
    calc spectralNorm (A - C * M * R)
        ≤ spectralNorm ((1 - C * C.pinv) * A) + spectralNorm (A * (1 - R.pinv * R)) :=
          spectralNorm_sub_curMiddleMatrix_le A C R
      _ ≤ D.γ ⟨k, hkn⟩ * spectralNorm (gcurBlockT22 hkn.le T) * η_p +
            D.γ ⟨k, hkn⟩ * spectralNorm (gcurTailT hkn.le T) * η_s := add_le_add h1 h2
      _ = D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
            η_s * spectralNorm (gcurTailT hkn.le T)) := by ring
  have hmono : D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
        η_s * spectralNorm (gcurTailT hkn.le T)) ≤
      D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (gcurTailT hkn.le T) := by
    have hsum : η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T) ≤
        (η_p + η_s) * spectralNorm (gcurTailT hkn.le T) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hT22_le (spectralNorm_nonneg _)) le_rfl
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (h.2.2.2.1 ⟨k, hkn⟩).1
  exact ⟨hcur, hmono⟩

/-- End-to-end spectral error bound for the DEIM-GCUR construction `G := deimGCUR D hkn.le A B`,
discharging the invertibility conditions `IsUnit (Q_kᵀ * G.selP)` and `IsUnit (G.selSAᵀ * U_k)`
from `gcur_deimGCUR_spec` and QR block invertibility. -/
theorem gcur_theorem1_deimGCUR {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hnm : n ≤ m) (hk1 : 1 ≤ k) (hkn : k < n)
    {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular)
    (hT_unit : IsUnit T) (hY : D.Y = Q * T) :
    let G := deimGCUR D hkn.le A B
    let Q_k := leadingCols hkn.le Q
    let U_k := leadingCols hkn.le D.U
    let η_p := spectralNorm (Q_kᵀ * G.selP)⁻¹
    let η_s := spectralNorm (G.selSAᵀ * U_k)⁻¹
    IsUnit (Q_kᵀ * G.selP) ∧ IsUnit (G.selSAᵀ * U_k) ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ∧
      D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ≤
        D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (gcurTailT hkn.le T) ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (tailCols hkn.le D.Y) := by
  intro G Q_k U_k η_p η_s
  obtain ⟨hdistinct, -, hSAU, -, hQR⟩ := gcur_deimGCUR_spec h hkn.le
  obtain ⟨hp_inj, hsA_inj, _⟩ := G.hasDistinctIndices_iff.mp hdistinct
  obtain ⟨hYp, -, -, -, -, -, -, -, hThat_norm, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  obtain ⟨hTk_unit, -⟩ := gcur_isUnit_qr_blocks hT hT_unit hkn.le
  have hInvP : IsUnit (Q_kᵀ * G.selP) := hQR Q_k (gcurBlockTk hkn.le T) hYp hTk_unit
  have hInvP' : IsUnit (Q_kᵀ * deimSelectionMatrix G.p) := by
    rwa [← GeneralizedCUR.selP_def]
  have hInvS' : IsUnit ((deimSelectionMatrix G.sA)ᵀ * U_k) := by
    rwa [← GeneralizedCUR.selSA_def]
  obtain ⟨h1, h2⟩ :=
    gcur_theorem1_error_bound h hnm hk1 hkn hQ hT hY hp_inj hsA_inj hInvP' hInvS'
  have happrox : G.approxA A = (A * deimSelectionMatrix G.p) *
      curMiddleMatrix A (A * deimSelectionMatrix G.p) ((deimSelectionMatrix G.sA)ᵀ * A) *
      ((deimSelectionMatrix G.sA)ᵀ * A) := by
    rw [G.approxA_eq, G.selP_def, G.selSA_def, deimGCUR_mA, deimGCUR_p, deimGCUR_sA]
  rw [← happrox, ← G.selP_def, ← G.selSA_def] at h1
  rw [← G.selP_def, ← G.selSA_def] at h2
  have h3 : spectralNorm (A - G.approxA A) ≤
      D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (tailCols hkn.le D.Y) := by
    rw [← hThat_norm]
    exact h1.trans h2
  exact ⟨hInvP, hSAU, h1, h2, h3⟩

/-- Unconditional existence of a Van Loan GSVD `D`, QR factorization `D.Y = Q * T`, and full
`deimGCUR` approximation error bound whenever `n ≤ m`, `n ≤ d`, `B.rank = n`, and
`1 ≤ k < n`. -/
theorem gcur_exists_deimGCUR_error_bound {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (hnm : n ≤ m) (hnd : n ≤ d) (hB : B.rank = n) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (D : VanLoanGSVD m d n) (Q T : Matrix (Fin n) (Fin n) ℝ),
      D.IsGSVD A B ∧ Q.IsOrthonormalCols ∧ T.IsUpperTriangular ∧ IsUnit T ∧ D.Y = Q * T ∧
      let G := deimGCUR D hkn.le A B
      let Q_k := leadingCols hkn.le Q
      let U_k := leadingCols hkn.le D.U
      let η_p := spectralNorm (Q_kᵀ * G.selP)⁻¹
      let η_s := spectralNorm (G.selSAᵀ * U_k)⁻¹
      IsUnit (Q_kᵀ * G.selP) ∧ IsUnit (G.selSAᵀ * U_k) ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ∧
      D.γ ⟨k, hkn⟩ * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_s * spectralNorm (gcurTailT hkn.le T)) ≤
        D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (gcurTailT hkn.le T) ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨k, hkn⟩ * (η_p + η_s) * spectralNorm (tailCols hkn.le D.Y) := by
  obtain ⟨D, hD⟩ := exists_vanLoanGSVD_of_rank_eq hnm hnd hB
  obtain ⟨Q, T, hQ, -, hT, -, hT_unit, hY⟩ := gcur_exists_qr_Y hD
  obtain ⟨hInvP, hInvS, h1, h2, h3⟩ :=
    gcur_theorem1_deimGCUR hD hnm hk1 hkn hQ hT hT_unit hY
  exact ⟨D, Q, T, hD, hQ, hT, hT_unit, hY, hInvP, hInvS, h1, h2, h3⟩

/-- Second-matrix (`B`-side) GSVD-based spectral error bound for `B - C_B * M_B * R_B`: since `D.σ`
is monotone rather than antitone, the trailing factor is bounded by `D.σ ⟨n - 1, _⟩`. -/
theorem gcur_theorem1_error_bound_B {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hnd : n ≤ d) (hk1 : 1 ≤ k) (hkn : k < n) {Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular) (hY : D.Y = Q * T)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    {sB : Fin k → Fin d} (hsB : Function.Injective sB)
    (hInvP : IsUnit ((leadingCols hkn.le Q)ᵀ * deimSelectionMatrix p))
    (hInvSB : IsUnit ((deimSelectionMatrix sB)ᵀ * leadingCols hkn.le D.V)) :
    let P := deimSelectionMatrix p
    let S_B := deimSelectionMatrix sB
    let C_B := B * P
    let R_B := S_Bᵀ * B
    let M_B := curMiddleMatrix B C_B R_B
    let Q_k := leadingCols hkn.le Q
    let V_k := leadingCols hkn.le D.V
    let η_p := spectralNorm (Q_kᵀ * P)⁻¹
    let η_sB := spectralNorm (S_Bᵀ * V_k)⁻¹
    let σ_max := D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩
    spectralNorm (B - C_B * M_B * R_B) ≤
        σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_sB * spectralNorm (gcurTailT hkn.le T)) ∧
      σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_sB * spectralNorm (gcurTailT hkn.le T)) ≤
        σ_max * (η_p + η_sB) * spectralNorm (gcurTailT hkn.le T) := by
  intro P S_B C_B R_B M_B Q_k V_k η_p η_sB σ_max
  obtain ⟨hYp, hYt1, hYt2, -, -, -, -, hT22_le, -, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  have hB_split : B = leadingCols hkn.le D.V * D.sigmaPrefix hkn.le * (leadingCols hkn.le D.Y)ᵀ +
      tailCols hkn.le D.V * D.sigmaTail hkn.le * (tailCols hkn.le D.Y)ᵀ := by
    have hsub := h.sub_truncApproxB_eq hkn.le
    rw [VanLoanGSVD.truncApproxB_def] at hsub
    exact sub_eq_iff_eq_add'.mp hsub
  have hBR : B * (1 - Q_k * Q_kᵀ) =
      tailCols hkn.le D.V * D.sigmaTail hkn.le * (gcurBlockT22 hkn.le T)ᵀ *
        (tailCols hkn.le Q)ᵀ :=
    qr_submatrix_right_proj_eq hkn.le hB_split hQ hYp hYt2
  have hLB : (1 - V_k * V_kᵀ) * B =
      tailCols hkn.le D.V * D.sigmaTail hkn.le * (gcurTailT hkn.le T)ᵀ * Qᵀ := by
    rw [left_proj_sub_prefix_eq hkn.le h.2.1 hB_split, hYt1, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hsig_norm : spectralNorm (D.sigmaTail hkn.le) = σ_max :=
    spectralNorm_sigmaTail_eq h hkn
  have hBR_up : spectralNorm (B * (1 - Q_k * Q_kᵀ)) ≤
      σ_max * spectralNorm (gcurBlockT22 hkn.le T) := by
    rw [hBR, (hQ.tailCols hkn.le).spectralNorm_mul_transpose_right, Matrix.mul_assoc,
      (h.2.1.tailCols hkn.le).spectralNorm_mul_left, ← hsig_norm,
      ← spectralNorm_transpose (gcurBlockT22 hkn.le T)]
    exact spectralNorm_mul_le (D.sigmaTail hkn.le) (gcurBlockT22 hkn.le T)ᵀ
  have hLB_up : spectralNorm ((1 - V_k * V_kᵀ) * B) ≤
      σ_max * spectralNorm (gcurTailT hkn.le T) := by
    rw [hLB, hQ.spectralNorm_mul_transpose_right, Matrix.mul_assoc,
      (h.2.1.tailCols hkn.le).spectralNorm_mul_left, ← hsig_norm,
      ← spectralNorm_transpose (gcurTailT hkn.le T)]
    exact spectralNorm_mul_le (D.sigmaTail hkn.le) (gcurTailT hkn.le T)ᵀ
  obtain ⟨-, -, hcur_raw⟩ := deim_cur_proj_bounds_of_residuals hk1 (lt_of_lt_of_le hkn hnd) hkn B
    (h.2.1.leadingCols hkn.le) (hQ.leadingCols hkn.le) hp hsB hInvP hInvSB hBR_up hLB_up
  have hcur : spectralNorm (B - C_B * M_B * R_B) ≤
      σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
        η_sB * spectralNorm (gcurTailT hkn.le T)) :=
    hcur_raw.trans_eq (by ring)
  have hmono : σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
        η_sB * spectralNorm (gcurTailT hkn.le T)) ≤
      σ_max * (η_p + η_sB) * spectralNorm (gcurTailT hkn.le T) := by
    have hsum : η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_sB * spectralNorm (gcurTailT hkn.le T) ≤
        (η_p + η_sB) * spectralNorm (gcurTailT hkn.le T) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hT22_le (spectralNorm_nonneg _)) le_rfl
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (h.2.2.2.2.1 _).1
  exact ⟨hcur, hmono⟩

/-- End-to-end second-matrix (`B`-side) spectral error bound for `G := deimGCUR D hkn.le A B`. -/
theorem gcur_theorem1_deimGCUR_B {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hnd : n ≤ d) (hk1 : 1 ≤ k) (hkn : k < n)
    {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) (hT : T.IsUpperTriangular)
    (hT_unit : IsUnit T) (hY : D.Y = Q * T) :
    let G := deimGCUR D hkn.le A B
    let Q_k := leadingCols hkn.le Q
    let V_k := leadingCols hkn.le D.V
    let η_p := spectralNorm (Q_kᵀ * G.selP)⁻¹
    let η_sB := spectralNorm (G.selSBᵀ * V_k)⁻¹
    let σ_max := D.σ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos⟩
    IsUnit (Q_kᵀ * G.selP) ∧ IsUnit (G.selSBᵀ * V_k) ∧
      spectralNorm (B - G.approxB B) ≤
        σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_sB * spectralNorm (gcurTailT hkn.le T)) ∧
      σ_max * (η_p * spectralNorm (gcurBlockT22 hkn.le T) +
          η_sB * spectralNorm (gcurTailT hkn.le T)) ≤
        σ_max * (η_p + η_sB) * spectralNorm (gcurTailT hkn.le T) ∧
      spectralNorm (B - G.approxB B) ≤
        σ_max * (η_p + η_sB) * spectralNorm (tailCols hkn.le D.Y) := by
  intro G Q_k V_k η_p η_sB σ_max
  obtain ⟨hdistinct, -, -, hSBV, hQR⟩ := gcur_deimGCUR_spec h hkn.le
  obtain ⟨hp_inj, _, hsB_inj⟩ := G.hasDistinctIndices_iff.mp hdistinct
  obtain ⟨hYp, -, -, -, -, -, -, -, hThat_norm, -⟩ :=
    gcur_qr_partition_identities h hkn.le hQ hT hY
  obtain ⟨hTk_unit, -⟩ := gcur_isUnit_qr_blocks hT hT_unit hkn.le
  have hInvP : IsUnit (Q_kᵀ * G.selP) := hQR Q_k (gcurBlockTk hkn.le T) hYp hTk_unit
  have hInvP' : IsUnit (Q_kᵀ * deimSelectionMatrix G.p) := by
    rwa [← GeneralizedCUR.selP_def]
  have hInvSB' : IsUnit ((deimSelectionMatrix G.sB)ᵀ * V_k) := by
    rwa [← GeneralizedCUR.selSB_def]
  obtain ⟨h1, h2⟩ :=
    gcur_theorem1_error_bound_B h hnd hk1 hkn hQ hT hY hp_inj hsB_inj hInvP' hInvSB'
  have happrox : G.approxB B = (B * deimSelectionMatrix G.p) *
      curMiddleMatrix B (B * deimSelectionMatrix G.p) ((deimSelectionMatrix G.sB)ᵀ * B) *
      ((deimSelectionMatrix G.sB)ᵀ * B) := by
    rw [G.approxB_eq, G.selP_def, G.selSB_def, deimGCUR_mB, deimGCUR_p, deimGCUR_sB]
  rw [← happrox, ← G.selP_def, ← G.selSB_def] at h1
  rw [← G.selP_def, ← G.selSB_def] at h2
  have h3 : spectralNorm (B - G.approxB B) ≤
      σ_max * (η_p + η_sB) * spectralNorm (tailCols hkn.le D.Y) := by
    rw [← hThat_norm]
    exact h1.trans h2
  exact ⟨hInvP, hSBV, h1, h2, h3⟩

section Witness

private lemma witness_gsvd_433_ok :
    let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of
      ![![169 / 125, 0, 224 / 125], ![693 / 500, 0, 507 / 125],
        ![0, 8 / 5, 0], ![0, 32 / 15, 0]]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    ∃ D : VanLoanGSVD 4 3 3,
      D.IsGSVD A B ∧ A.rank = 3 ∧ B.rank = 3 ∧ B ≠ 1 ∧ ∀ i, 0 < D.γ i := by
  intro A B
  let U : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of
    ![![3 / 5, 0, -4 / 5], ![4 / 5, 0, 3 / 5], ![0, 3 / 5, 0], ![0, 4 / 5, 0]]
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
  let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
  let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![1, 1 / 2, 1 / 3] * V * Matrix.diagonal σ
  let D : VanLoanGSVD 4 3 3 := ⟨U, V, X₀, γ, σ⟩
  let Y₀ : Matrix (Fin 3) (Fin 3) ℝ := B * V * Matrix.diagonal ![13 / 5, 5 / 3, 13 / 12]
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_four] <;> norm_num
  have hV_orth : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hXYt : X₀ * Y₀ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [X₀, Y₀, V, B, σ, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hYtX : Y₀ᵀ * X₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [X₀, Y₀, V, B, σ, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hX_unit : IsUnit X₀ := ⟨⟨X₀, Y₀ᵀ, hXYt, hYtX⟩, rfl⟩
  have hYt_eq : D.Yᵀ = Y₀ᵀ := by
    rw [VanLoanGSVD.transpose_Y]
    exact Matrix.inv_eq_right_inv hXYt
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [γ, σ]
  have hγ_anti : Antitone γ := fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
    have hle : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [γ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  have hσ_mono : Monotone σ := fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
    have hle : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [σ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  have hA_eq : A = D.U * D.gammaMat * D.Yᵀ := by
    rw [hYt_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, D, U, Y₀, V, B, γ, VanLoanGSVD.gammaMat_def, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.sum_univ_three] <;> norm_num
  have hB_eq : B = D.V * D.sigmaMat * D.Yᵀ := by
    rw [hYt_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [D, V, Y₀, B, σ, VanLoanGSVD.sigmaMat_def, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.sum_univ_three] <;> norm_num
  have hD : D.IsGSVD A B :=
    ⟨hU_orth, hV_orth, hX_unit, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hA_eq, hB_eq⟩
  have hγ_pos : ∀ i, 0 < D.γ i := fun i ↦ by fin_cases i <;> dsimp [D, γ] <;> norm_num
  have hσ_pos : ∀ i, 0 < D.σ i := fun i ↦ by fin_cases i <;> dsimp [D, σ] <;> norm_num
  have hArank : A.rank = 3 := hD.rank_left_eq_iff_forall_gamma_pos.mpr hγ_pos
  have hBrank : B.rank = 3 := hD.rank_right_eq_iff_forall_sigma_pos.mpr hσ_pos
  have hBne : B ≠ 1 := fun h1 ↦ by
    have h11 := congrFun (congrFun h1 1) 1
    simp [B] at h11
  exact ⟨D, hD, hArank, hBrank, hBne, hγ_pos⟩

end Witness

/-- Concrete non-degenerate rectangular witness (`m = 4, d = 3, n = 3, k = 2`, full-rank `A`,
non-identity diagonal `B = diag(1, 2, 3)`) demonstrating joint satisfiability of all GSVD, rank,
invertibility, and error-bound hypotheses on `deimGCUR`. -/
theorem gcur_theorem1_intended_domain_witness :
    let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of
      ![![169 / 125, 0, 224 / 125], ![693 / 500, 0, 507 / 125],
        ![0, 8 / 5, 0], ![0, 32 / 15, 0]]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    ∃ (D : VanLoanGSVD 4 3 3) (Q T : Matrix (Fin 3) (Fin 3) ℝ),
      D.IsGSVD A B ∧ A.rank = 3 ∧ B.rank = 3 ∧ B ≠ 1 ∧
      Q.IsOrthonormalCols ∧ T.IsUpperTriangular ∧ IsUnit T ∧ D.Y = Q * T ∧
      let G := deimGCUR D (by decide : 2 ≤ 3) A B
      let Q_2 := leadingCols (by decide : 2 ≤ 3) Q
      let U_2 := leadingCols (by decide : 2 ≤ 3) D.U
      let η_p := spectralNorm (Q_2ᵀ * G.selP)⁻¹
      let η_s := spectralNorm (G.selSAᵀ * U_2)⁻¹
      Function.Injective G.p ∧ Function.Injective G.sA ∧ Function.Injective G.sB ∧
      (G.colA A).rank = 2 ∧ (G.rowA A).rank = 2 ∧
      IsUnit (Q_2ᵀ * G.selP) ∧ IsUnit (G.selSAᵀ * U_2) ∧
      0 < D.γ ⟨2, by decide⟩ ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨2, by decide⟩ * (η_p * spectralNorm (gcurBlockT22 (by decide : 2 ≤ 3) T) +
          η_s * spectralNorm (gcurTailT (by decide : 2 ≤ 3) T)) ∧
      D.γ ⟨2, by decide⟩ * (η_p * spectralNorm (gcurBlockT22 (by decide : 2 ≤ 3) T) +
          η_s * spectralNorm (gcurTailT (by decide : 2 ≤ 3) T)) ≤
        D.γ ⟨2, by decide⟩ * (η_p + η_s) * spectralNorm (gcurTailT (by decide : 2 ≤ 3) T) ∧
      spectralNorm (A - G.approxA A) ≤
        D.γ ⟨2, by decide⟩ * (η_p + η_s) * spectralNorm (tailCols (by decide : 2 ≤ 3) D.Y) := by
  intro A B
  obtain ⟨D, hD, hArank, hBrank, hBne, hγ_pos⟩ := witness_gsvd_433_ok
  obtain ⟨Q, T, hQ, -, hT, -, hT_unit, hY⟩ := gcur_exists_qr_Y hD
  let G := deimGCUR D (by decide : 2 ≤ 3) A B
  obtain ⟨hdistinct, -, hSAU, -, -⟩ :=
    gcur_deimGCUR_spec hD (by decide : 2 ≤ 3)
  obtain ⟨hp_inj, hsA_inj, hsB_inj⟩ := G.hasDistinctIndices_iff.mp hdistinct
  obtain ⟨hInvP, hInvS, h1, h2, h3⟩ :=
    gcur_theorem1_deimGCUR hD (by decide : 3 ≤ 4) (by decide : 1 ≤ 2) (by decide : 2 < 3)
      hQ hT hT_unit hY
  have hΓ_unit : IsUnit D.gammaMat := by
    rw [VanLoanGSVD.gammaMat_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i ↦ Ne.isUnit (hγ_pos i).ne'
  have hGY_unit : IsUnit (D.gammaMat * D.Yᵀ) := by
    refine hΓ_unit.mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hD.isUnit_Y
  have hA_eq : A = D.U * D.gammaMat * D.Yᵀ := hD.2.2.2.2.2.2.2.2.1
  have hcol_rank : (G.colA A).rank = 2 := by
    have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
      rw [hA_eq, Matrix.mul_assoc D.U, ← Matrix.mulVec_mulVec x,
        ← Matrix.mulVec_mulVec y] at hxy
      exact Matrix.mulVec_injective_of_isUnit hGY_unit (hD.1.mulVec_injective hxy)
    have hP_orth : G.selP.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, G.selP_def]
      exact deimSelectionMatrix_transpose_mul_self hp_inj
    have hCA_inj : Function.Injective (G.colA A).mulVec := fun x y hxy ↦ by
      rw [G.colA_def] at hxy
      exact hP_orth.mulVec_injective (hA_inj <| by
        simpa only [Matrix.mulVec_mulVec] using hxy)
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hCA_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hrow_rank : (G.rowA A).rank = 2 := by
    have hrow_eq : G.rowA A = (G.selSAᵀ * D.U) * (D.gammaMat * D.Yᵀ) := by
      rw [G.rowA_def, hA_eq]
      simp only [Matrix.mul_assoc]
    have hrank_le : (G.rowA A).rank ≤ 2 := by
      simpa only [Fintype.card_fin] using (G.rowA A).rank_le_card_height
    have hprefix : (G.selSAᵀ * D.U) * leadingCols (by decide : 2 ≤ 3) 1 =
        G.selSAᵀ * leadingCols (by decide : 2 ≤ 3) D.U := by
      rw [Matrix.mul_assoc]
      congr 1
      ext i j
      rw [Matrix.mul_apply, leadingCols_apply]
      rw [Finset.sum_eq_single (Fin.castLE (by decide : 2 ≤ 3) j)]
      · simp [leadingCols_apply]
      · intro l _ hl
        have hne : l ≠ Fin.castLE (by decide : 2 ≤ 3) j := hl
        simp [leadingCols_apply, Matrix.one_apply_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsub_rank : (G.selSAᵀ * leadingCols (by decide : 2 ≤ 3) D.U).rank = 2 := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_isUnit hSAU),
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hSU_rank : 2 ≤ (G.selSAᵀ * D.U).rank :=
      hsub_rank.symm.trans_le (by rw [← hprefix]; exact Matrix.rank_mul_le_left _ _)
    have hrow_ge : 2 ≤ (G.rowA A).rank := by
      rw [hrow_eq]
      have hdet : IsUnit (D.gammaMat * D.Yᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hGY_unit
      have hinv_eq : G.selSAᵀ * D.U =
          ((G.selSAᵀ * D.U) * (D.gammaMat * D.Yᵀ)) * (D.gammaMat * D.Yᵀ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      have hle : (G.selSAᵀ * D.U).rank ≤ ((G.selSAᵀ * D.U) * (D.gammaMat * D.Yᵀ)).rank := by
        conv_lhs => rw [hinv_eq]
        exact Matrix.rank_mul_le_left _ _
      exact hSU_rank.trans hle
    exact le_antisymm hrank_le hrow_ge
  exact ⟨D, Q, T, hD, hArank, hBrank, hBne, hQ, hT, hT_unit, hY, hp_inj, hsA_inj, hsB_inj,
    hcol_rank, hrow_rank, hInvP, hInvS, hγ_pos ⟨2, by decide⟩, h1, h2, h3⟩

end TheoremOne

end Papers.arxiv_2107_03126
