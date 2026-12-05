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

/-!
# Generalized CUR Definitions, Interpolative Decompositions, and DEIM-GCUR Algorithm

Definitions, structural APIs, middle-matrix optimality, generalized interpolative decompositions,
and the deterministic DEIM-guided GCUR algorithm (Sections 3 and 4.1, ``,
``, ``, `\eqref{eq:ID}`, ``) of
Perfect Y. Gidisu and Michiel E. Hochstenbach, *A Generalized CUR decomposition for matrix pairs*
(`gcur.tex`, `arXiv:2107.03126`, lines 305–441), inside
`namespace Papers.arxiv_2107_03126`.

## Main declarations

- **DEIM projector, Algorithm 3.1, and basis invariance**:
  `Papers.arxiv_2107_03126.gcur_deim_proj_interp`,
  `Papers.arxiv_2107_03126.gcur_alg1_deim_recurrence`,
  `Papers.arxiv_2107_03126.gcur_alg1_deim_inf_norm_and_nonzero`,
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance`,
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance_of_mul`,
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance_qr`.
- **Generalized CUR structure, middle matrix, and optimality**:
  `Papers.arxiv_2107_03126.GeneralizedCUR`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.selP`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.selSA`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.selSB`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.colA`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.rowA`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.colB`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.rowB`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.approxA`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.approxB`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.HasDistinctIndices`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.withPinvMiddle`,
  `Papers.arxiv_2107_03126.gcur_middle_gram_inv`,
  `Papers.arxiv_2107_03126.gcur_middle_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcur_middle_seq_spectral_opt`,
  `Papers.arxiv_2107_03126.gcur_submatrix_inv_cur_interp`.
- **Generalized Interpolative Decomposition (`\eqref{eq:ID}`)**:
  `Papers.arxiv_2107_03126.gcurColID`, `Papers.arxiv_2107_03126.gcurRowID`,
  `Papers.arxiv_2107_03126.gcurColID_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcurRowID_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcurColID_spectral_opt`,
  `Papers.arxiv_2107_03126.gcurRowID_spectral_opt`,
  `Papers.arxiv_2107_03126.gcurColID_self`,
  `Papers.arxiv_2107_03126.gcurRowID_self`,
  `Papers.arxiv_2107_03126.gcurColID_mul_deimSelectionMatrix`,
  `Papers.arxiv_2107_03126.transpose_deimSelectionMatrix_mul_gcurRowID`,
  `Papers.arxiv_2107_03126.gcur_id_pair`.
- **DEIM-type GCUR construction (Algorithm 4.1)**:
  `Papers.arxiv_2107_03126.deimGCUR`,
  `Papers.arxiv_2107_03126.gcur_deimGCUR_spec`,
  `Papers.arxiv_2107_03126.gcur_alg2_deim_gcur_recurrence`.

## Source correspondence

Corresponds to `gcur.tex` (`arXiv:2107.03126`), lines 305–441:
- Section 3 (``, lines 305–321):
  `Papers.arxiv_2107_03126.gcur_deim_proj_interp`.
- Algorithm 3.1 (``, lines 322–341):
  `Papers.arxiv_2107_03126.gcur_alg1_deim_recurrence`,
  `Papers.arxiv_2107_03126.gcur_alg1_deim_inf_norm_and_nonzero`.
- Proposition 3.1 (``, lines 343–348):
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance`,
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance_of_mul`,
  `Papers.arxiv_2107_03126.gcur_pp2_basis_invariance_qr`.
- Section 4.1 (``, lines 349–372) and Definition 4.1 (``, lines
  353–365): `Papers.arxiv_2107_03126.GeneralizedCUR`,
  `Papers.arxiv_2107_03126.GeneralizedCUR.withPinvMiddle`,
  `Papers.arxiv_2107_03126.gcur_middle_gram_inv`,
  `Papers.arxiv_2107_03126.gcur_middle_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcur_middle_seq_spectral_opt`,
  `Papers.arxiv_2107_03126.gcur_submatrix_inv_cur_interp`.
- Generalized Interpolative Decomposition (`\eqref{eq:ID}`, lines 401–407):
  `Papers.arxiv_2107_03126.gcurColID`, `Papers.arxiv_2107_03126.gcurRowID`,
  `Papers.arxiv_2107_03126.gcurColID_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcurRowID_frobenius_opt`,
  `Papers.arxiv_2107_03126.gcurColID_spectral_opt`,
  `Papers.arxiv_2107_03126.gcurRowID_spectral_opt`,
  `Papers.arxiv_2107_03126.gcur_id_pair`.
- Algorithm 4.1 (``, lines 411–441):
  `Papers.arxiv_2107_03126.deimGCUR`,
  `Papers.arxiv_2107_03126.gcur_deimGCUR_spec`,
  `Papers.arxiv_2107_03126.gcur_alg2_deim_gcur_recurrence`.

## Formalization Notes

- **`gcur.tex:371` (2-norm vs. Frobenius optimality of the middle matrix)**: the prose states that
  `M_A = (C_Aᵀ C_A)⁻¹ C_Aᵀ A R_Aᵀ (R_A R_Aᵀ)⁻¹` minimizes `‖A - C M R‖` and that both
  projection steps are optimal for the 2-norm error. Formally, `Matrix.curMiddleMatrix` minimizes
  the Frobenius norm `‖A - C M R‖_F` jointly over all `M`
  (`Papers.arxiv_2107_03126.gcur_middle_frobenius_opt`), while the two sequential projections
  `(1 - C C⁺) A` and `W (1 - R⁺ R)` are each optimal in the Euclidean spectral 2-norm
  (`Papers.arxiv_2107_03126.gcur_middle_seq_spectral_opt`). Also note `gcur.tex:364` writes
  `k < n` in Definition 4.1 (``), while Algorithm 4.1 (``) and
  the structural properties apply for `k ≤ n`.
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. DEIM Projector, Algorithm 3.1, and Basis Invariance -/

section DeimSection

/-- **DEIM interpolatory projector properties**: for `U` with linearly independent columns,
deterministic greedy DEIM yields injective indices `s`, invertible `Sᵀ * U`, idempotent projector
`𝕊 = deimProj U S`, and exact coordinate interpolation `Sᵀ *ᵥ (𝕊 *ᵥ x) = Sᵀ *ᵥ x`. -/
theorem gcur_deim_proj_interp {m k : ℕ} [NeZero m] {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : LinearIndependent ℝ U.col) :
    let s := deimDetIndices U
    let S := deimSelectionMatrix s
    let 𝕊 := deimProj U S
    Function.Injective s ∧ IsUnit (Sᵀ * U) ∧ 𝕊 * 𝕊 = 𝕊 ∧
      ∀ x : Fin m → ℝ, Sᵀ *ᵥ (𝕊 *ᵥ x) = Sᵀ *ᵥ x := by
  intro s S 𝕊
  have hinj : Function.Injective s := deimDetIndices_injective hU
  have hInv : IsUnit (Sᵀ * U) := isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices hU
  exact ⟨hinj, hInv, deimProj_mul_self hInv, fun x ↦ deimProj_interp_eq hInv x⟩

private lemma deimDetIndicesPrefix_castLE {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    {k : ℕ} (U : Matrix n (Fin k) ℝ) :
    ∀ {l m : ℕ} (hl : l ≤ k) (hm : m ≤ k) (hlm : l ≤ m) (a : Fin l),
      deimDetIndicesPrefix U m hm ⟨a.1, lt_of_lt_of_le a.2 hlm⟩ =
        deimDetIndicesPrefix U l hl a := by
  intro l m
  induction m generalizing l with
  | zero =>
    intro hl hm hlm a
    exact absurd (lt_of_lt_of_le a.2 hlm) (Nat.not_lt_zero _)
  | succ m ih =>
    intro hl hm hlm a
    by_cases hlm_eq : l = m + 1
    · subst hlm_eq; rfl
    · have hlm' : l ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hlm hlm_eq)
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hcast : (⟨a.1, lt_of_lt_of_le a.2 hlm⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨a.1, lt_of_lt_of_le a.2 hlm'⟩ := by rfl
      rw [deimDetIndicesPrefix_succ, deimDetGreedyStep_def, hcast, Fin.snoc_castSucc]
      exact ih hl hm' hlm' a

private lemma deimDetIndices_apply_eq {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    {k : ℕ} (U : Matrix n (Fin k) ℝ) (j : ℕ) (hj : j < k) :
    deimDetIndices U ⟨j, hj⟩ =
      deimSmallestArgmax (deimResidual (deimPrefixMatrix U j hj.le)
        (deimDetIndicesPrefix U j hj.le) (fun i ↦ U i ⟨j, hj⟩)) := by
  have hcast : (⟨j, hj⟩ : Fin k) = ⟨(Fin.last j).1, lt_of_lt_of_le (Fin.last j).2 hj⟩ :=
    Fin.ext (Fin.val_last j).symm
  conv_lhs =>
    rw [deimDetIndices_def, hcast, deimDetIndicesPrefix_castLE U hj le_rfl hj (Fin.last j),
      deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_last]

/-- **Deterministic greedy DEIM recurrence**: the initial index `s_0` maximizes `|(U(:, 0))_i|`
(breaking ties by smallest index), and each subsequent index `s_{j+1}` maximizes the magnitude of
the oblique DEIM residual of column `j + 1` against the prefix `U(:, 0..j)` and `s_{0..j}`. -/
theorem gcur_alg1_deim_recurrence {m k : ℕ} [NeZero m] (U : Matrix (Fin m) (Fin k) ℝ) :
    (∀ hk : 0 < k,
      deimDetIndices U ⟨0, hk⟩ = deimSmallestArgmax (fun i ↦ U i ⟨0, hk⟩)) ∧
    (∀ (j : ℕ) (hj : j + 1 < k),
      deimDetIndices U ⟨j + 1, hj⟩ =
        deimSmallestArgmax (deimResidual (deimPrefixMatrix U (j + 1) hj.le)
          (deimDetIndicesPrefix U (j + 1) hj.le) (fun i ↦ U i ⟨j + 1, hj⟩))) := by
  refine ⟨fun hk ↦ ?_, fun j hj ↦ deimDetIndices_apply_eq U (j + 1) hj⟩
  rw [deimDetIndices_apply_eq U 0 hk]
  congr 1
  rw [deimResidual_def]
  ext i
  simp

private lemma abs_deimSmallestArgmax_eq_norm {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    |v (deimSmallestArgmax v)| = ‖v‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_)
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (deimSmallestArgmax v)
  · simpa only [Real.norm_eq_abs] using le_abs_deimSmallestArgmax v i

/-- **Stepwise DEIM `ℓ∞` residual attainment and nonvanishing**: for `U` with linearly independent
columns, the first column is nonzero with `|U (s 0) 0| = ‖U(:, 0)‖_∞`, and each subsequent oblique
residual `r` is nonzero with `|r (s (j + 1))| = ‖r‖_∞`. -/
theorem gcur_alg1_deim_inf_norm_and_nonzero {m k : ℕ} [NeZero m]
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    (∀ hk : 0 < k,
      (fun i ↦ U i ⟨0, hk⟩) ≠ 0 ∧
      |U (deimDetIndices U ⟨0, hk⟩) ⟨0, hk⟩| = ‖fun i : Fin m ↦ U i ⟨0, hk⟩‖) ∧
    (∀ (j : ℕ) (hj : j + 1 < k),
      let r := deimResidual (deimPrefixMatrix U (j + 1) hj.le)
        (deimDetIndicesPrefix U (j + 1) hj.le) (fun i ↦ U i ⟨j + 1, hj⟩)
      r ≠ 0 ∧ |r (deimDetIndices U ⟨j + 1, hj⟩)| = ‖r‖) := by
  refine ⟨fun hk ↦ ⟨show U.col ⟨0, hk⟩ ≠ 0 from hU.ne_zero ⟨0, hk⟩, ?_⟩, fun j hj ↦ ?_⟩
  · rw [(gcur_alg1_deim_recurrence U).1 hk]
    exact abs_deimSmallestArgmax_eq_norm (fun i ↦ U i ⟨0, hk⟩)
  · intro r
    refine ⟨fun hr0 ↦ ?_, ?_⟩
    · dsimp only [r] at hr0
      rw [deimResidual_def] at hr0
      obtain ⟨c, hUc⟩ : ∃ c : Fin (j + 1) → ℝ,
          (fun i ↦ U i ⟨j + 1, hj⟩) = deimPrefixMatrix U (j + 1) hj.le *ᵥ c :=
        ⟨_, sub_eq_zero.mp hr0⟩
      have hcol : U.col ⟨j + 1, hj⟩ =
          ∑ a : Fin (j + 1), c a • U.col (Fin.castLE hj.le a) := by
        ext i; simpa [mulVec, dotProduct, mul_comm, deimPrefixMatrix_apply] using congrFun hUc i
      have hmem : U.col ⟨j + 1, hj⟩ ∈
          Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj.le)) := by
        rw [hcol]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj.le a, ⟨a, rfl⟩, rfl⟩)
      have hnotmem : (⟨j + 1, hj⟩ : Fin k) ∉ Set.range (Fin.castLE hj.le) := by
        rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
      exact hU.notMem_span_image hnotmem hmem
    · rw [(gcur_alg1_deim_recurrence U).2 j hj]
      exact abs_deimSmallestArgmax_eq_norm r

/-- **DEIM projector basis invariance (range form)**: for any full-column-rank matrix `U` and
orthonormal-column basis `Q` spanning `LinearMap.range U.mulVecLin`, invertibility of `Sᵀ * U`
implies invertibility of `Sᵀ * Q` and `deimProj U S = deimProj Q S`. -/
theorem gcur_pp2_basis_invariance {m k : ℕ} {U Q S : Matrix (Fin m) (Fin k) ℝ}
    (hU : Function.Injective U.mulVec) (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range U.mulVecLin = LinearMap.range Q.mulVecLin)
    (hInv : IsUnit (Sᵀ * U)) :
    IsUnit (Sᵀ * Q) ∧ deimProj U S = deimProj Q S :=
  deimProj_eq_of_isOrthonormalCols_of_range_eq hU hQ hrange hInv

/-- **DEIM projector basis invariance under invertible right multiplication**: if `U = Q * R` with
`Q.IsOrthonormalCols` and `IsUnit R`, and `IsUnit (Sᵀ * U)`, then `IsUnit (Sᵀ * Q)` and
`deimProj U S = deimProj Q S`. -/
theorem gcur_pp2_basis_invariance_of_mul {m k : ℕ} {U Q S : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsOrthonormalCols) (hR : IsUnit R)
    (hU : U = Q * R) (hInv : IsUnit (Sᵀ * U)) :
    IsUnit (Sᵀ * Q) ∧ deimProj U S = deimProj Q S := by
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    have hmul : Q *ᵥ (R *ᵥ x) = Q *ᵥ (R *ᵥ y) := by
      rwa [mulVec_mulVec, mulVec_mulVec, ← hU]
    exact Matrix.mulVec_injective_of_isUnit hR (hQ.mulVec_injective hmul)
  have hrange : LinearMap.range U.mulVecLin = LinearMap.range Q.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨R *ᵥ x, by rw [mulVec_mulVec, ← hU]⟩
    · rintro ⟨y, rfl⟩
      refine ⟨R⁻¹ *ᵥ y, ?_⟩
      rw [hU, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR), Matrix.mul_one]
  exact gcur_pp2_basis_invariance hU_inj hQ hrange hInv

/-- **DEIM projector basis invariance via thin QR**: when `U.mulVec` is injective, `k ≤ m`, and
`IsUnit (Sᵀ * U)`, there exist `Q` with orthonormal columns and upper-triangular positive-diagonal
`R` such that `U = Q * R`, `IsUnit (Sᵀ * Q)`, and `deimProj U S = deimProj Q S`. -/
theorem gcur_pp2_basis_invariance_qr {m k : ℕ} (hk : k ≤ m) {U S : Matrix (Fin m) (Fin k) ℝ}
    (hU : Function.Injective U.mulVec) (hInv : IsUnit (Sᵀ * U)) :
    ∃ (Q : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ i : Fin k, 0 < R i i) ∧
        U = Q * R ∧ IsUnit (Sᵀ * Q) ∧ deimProj U S = deimProj Q S := by
  obtain ⟨Q, R, hQ_unitary, hR_tri, _, hU_eq, hR_pos_imp⟩ := exists_thin_qr_factorization hk U
  have hQ : Q.IsOrthonormalCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] at hQ_unitary
    exact isOrthonormalCols_iff.mpr hQ_unitary
  have hU_rank : U.rank = k := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hU,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hR_pos : ∀ i : Fin k, 0 < R i i := hR_pos_imp hU_rank
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_pos i).ne'
  obtain ⟨hSQ, hP⟩ := deimProj_eq_of_eq_mul hU_eq hR_unit hInv
  exact ⟨Q, R, hQ, hR_tri, hR_pos, hU_eq, hSQ, hP⟩

end DeimSection

/-! ### 2. Generalized CUR Structure, Middle Matrix, and Interpolative Decomposition -/

section GcurStructure

/-- A rank-`k` generalized CUR factorization of an `(m × n, d × n)` matrix pair, storing shared
column indices `p`, left row indices `sA` and `sB`, and middle matrices `mA` and `mB`. -/
@[ext]
structure GeneralizedCUR (m d n k : ℕ) where
  /-- Column selection index map `p : Fin k → Fin n`. -/
  p : Fin k → Fin n
  /-- Row selection index map `sA : Fin k → Fin m` for `A`. -/
  sA : Fin k → Fin m
  /-- Row selection index map `sB : Fin k → Fin d` for `B`. -/
  sB : Fin k → Fin d
  /-- Middle matrix `M_A : Matrix (Fin k) (Fin k) ℝ` for `A`. -/
  mA : Matrix (Fin k) (Fin k) ℝ
  /-- Middle matrix `M_B : Matrix (Fin k) (Fin k) ℝ` for `B`. -/
  mB : Matrix (Fin k) (Fin k) ℝ

/-- Canonical column selection matrix `P = deimSelectionMatrix G.p`. -/
def GeneralizedCUR.selP {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    Matrix (Fin n) (Fin k) ℝ :=
  deimSelectionMatrix G.p

/-- Definitional expansion of `GeneralizedCUR.selP`. -/
theorem GeneralizedCUR.selP_def {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.selP = deimSelectionMatrix G.p := by rfl

@[simp, grind =]
theorem GeneralizedCUR.selP_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (i : Fin n) (j : Fin k) : G.selP i j = if i = G.p j then 1 else 0 := by
  rw [GeneralizedCUR.selP_def, deimSelectionMatrix_apply]

/-- Canonical row selection matrix `S_A = deimSelectionMatrix G.sA` for `A`. -/
def GeneralizedCUR.selSA {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    Matrix (Fin m) (Fin k) ℝ :=
  deimSelectionMatrix G.sA

/-- Definitional expansion of `GeneralizedCUR.selSA`. -/
theorem GeneralizedCUR.selSA_def {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.selSA = deimSelectionMatrix G.sA := by rfl

@[simp, grind =]
theorem GeneralizedCUR.selSA_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (i : Fin m) (j : Fin k) : G.selSA i j = if i = G.sA j then 1 else 0 := by
  rw [GeneralizedCUR.selSA_def, deimSelectionMatrix_apply]

/-- Canonical row selection matrix `S_B = deimSelectionMatrix G.sB` for `B`. -/
def GeneralizedCUR.selSB {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    Matrix (Fin d) (Fin k) ℝ :=
  deimSelectionMatrix G.sB

/-- Definitional expansion of `GeneralizedCUR.selSB`. -/
theorem GeneralizedCUR.selSB_def {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.selSB = deimSelectionMatrix G.sB := by rfl

@[simp, grind =]
theorem GeneralizedCUR.selSB_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (i : Fin d) (j : Fin k) : G.selSB i j = if i = G.sB j then 1 else 0 := by
  rw [GeneralizedCUR.selSB_def, deimSelectionMatrix_apply]

/-- Selected column factor `C_A = A * G.selP`. -/
def GeneralizedCUR.colA {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  A * G.selP

/-- Definitional expansion of `GeneralizedCUR.colA`. -/
theorem GeneralizedCUR.colA_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : G.colA A = A * G.selP := by rfl

@[simp, grind =]
theorem GeneralizedCUR.colA_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin k) :
    G.colA A i j = A i (G.p j) := by
  rw [GeneralizedCUR.colA_def, GeneralizedCUR.selP_def, mul_deimSelectionMatrix_eq_submatrix,
    submatrix_apply, id_eq]

@[simp, grind =]
theorem GeneralizedCUR.colA_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.colA (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Selected row factor `R_A = G.selSAᵀ * A`. -/
def GeneralizedCUR.rowA {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  G.selSAᵀ * A

/-- Definitional expansion of `GeneralizedCUR.rowA`. -/
theorem GeneralizedCUR.rowA_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : G.rowA A = G.selSAᵀ * A := by rfl

@[simp, grind =]
theorem GeneralizedCUR.rowA_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin k) (j : Fin n) :
    G.rowA A i j = A (G.sA i) j := by
  rw [GeneralizedCUR.rowA_def, GeneralizedCUR.selSA_def, transpose_deimSelectionMatrix_mul,
    submatrix_apply, id_eq]

@[simp, grind =]
theorem GeneralizedCUR.rowA_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.rowA (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Selected column factor `C_B = B * G.selP`. -/
def GeneralizedCUR.colB {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  B * G.selP

/-- Definitional expansion of `GeneralizedCUR.colB`. -/
theorem GeneralizedCUR.colB_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : G.colB B = B * G.selP := by rfl

@[simp, grind =]
theorem GeneralizedCUR.colB_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin k) :
    G.colB B i j = B i (G.p j) := by
  rw [GeneralizedCUR.colB_def, GeneralizedCUR.selP_def, mul_deimSelectionMatrix_eq_submatrix,
    submatrix_apply, id_eq]

@[simp, grind =]
theorem GeneralizedCUR.colB_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.colB (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Selected row factor `R_B = G.selSBᵀ * B`. -/
def GeneralizedCUR.rowB {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  G.selSBᵀ * B

/-- Definitional expansion of `GeneralizedCUR.rowB`. -/
theorem GeneralizedCUR.rowB_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : G.rowB B = G.selSBᵀ * B := by rfl

@[simp, grind =]
theorem GeneralizedCUR.rowB_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) (i : Fin k) (j : Fin n) :
    G.rowB B i j = B (G.sB i) j := by
  rw [GeneralizedCUR.rowB_def, GeneralizedCUR.selSB_def, transpose_deimSelectionMatrix_mul,
    submatrix_apply, id_eq]

@[simp, grind =]
theorem GeneralizedCUR.rowB_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.rowB (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- First-matrix GCUR approximation `A_k = G.colA A * G.mA * G.rowA A`. -/
def GeneralizedCUR.approxA {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  G.colA A * G.mA * G.rowA A

/-- Definitional expansion of `GeneralizedCUR.approxA`. -/
theorem GeneralizedCUR.approxA_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) : G.approxA A = G.colA A * G.mA * G.rowA A := by rfl

/-- Selection-matrix expansion `G.approxA A = (A * G.selP) * G.mA * (G.selSAᵀ * A)`. -/
theorem GeneralizedCUR.approxA_eq {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    G.approxA A = (A * G.selP) * G.mA * (G.selSAᵀ * A) := by
  rw [GeneralizedCUR.approxA_def, GeneralizedCUR.colA_def, GeneralizedCUR.rowA_def]

@[simp, grind =]
theorem GeneralizedCUR.approxA_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    G.approxA A i j = ∑ a : Fin k, ∑ b : Fin k, A i (G.p a) * G.mA a b * A (G.sA b) j := by
  rw [GeneralizedCUR.approxA_def, Matrix.mul_apply]
  calc ∑ b : Fin k, (G.colA A * G.mA) i b * G.rowA A b j
      = ∑ b : Fin k, (∑ a : Fin k, A i (G.p a) * G.mA a b) * A (G.sA b) j := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply, GeneralizedCUR.rowA_apply]
        simp_rw [GeneralizedCUR.colA_apply]
    _ = ∑ b : Fin k, ∑ a : Fin k, A i (G.p a) * G.mA a b * A (G.sA b) j :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul ..
    _ = ∑ a : Fin k, ∑ b : Fin k, A i (G.p a) * G.mA a b * A (G.sA b) j := Finset.sum_comm

@[simp, grind =]
theorem GeneralizedCUR.approxA_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.approxA (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Second-matrix GCUR approximation `B_k = G.colB B * G.mB * G.rowB B`. -/
def GeneralizedCUR.approxB {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  G.colB B * G.mB * G.rowB B

/-- Definitional expansion of `GeneralizedCUR.approxB`. -/
theorem GeneralizedCUR.approxB_def {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) : G.approxB B = G.colB B * G.mB * G.rowB B := by rfl

/-- Selection-matrix expansion `G.approxB B = (B * G.selP) * G.mB * (G.selSBᵀ * B)`. -/
theorem GeneralizedCUR.approxB_eq {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    G.approxB B = (B * G.selP) * G.mB * (G.selSBᵀ * B) := by
  rw [GeneralizedCUR.approxB_def, GeneralizedCUR.colB_def, GeneralizedCUR.rowB_def]

@[simp, grind =]
theorem GeneralizedCUR.approxB_apply {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (B : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    G.approxB B i j = ∑ a : Fin k, ∑ b : Fin k, B i (G.p a) * G.mB a b * B (G.sB b) j := by
  rw [GeneralizedCUR.approxB_def, Matrix.mul_apply]
  calc ∑ b : Fin k, (G.colB B * G.mB) i b * G.rowB B b j
      = ∑ b : Fin k, (∑ a : Fin k, B i (G.p a) * G.mB a b) * B (G.sB b) j := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply, GeneralizedCUR.rowB_apply]
        simp_rw [GeneralizedCUR.colB_apply]
    _ = ∑ b : Fin k, ∑ a : Fin k, B i (G.p a) * G.mB a b * B (G.sB b) j :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul ..
    _ = ∑ a : Fin k, ∑ b : Fin k, B i (G.p a) * G.mB a b * B (G.sB b) j := Finset.sum_comm

@[simp, grind =]
theorem GeneralizedCUR.approxB_zero {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.approxB (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Predicate asserting that `G : GeneralizedCUR m d n k` has injective column and row selection
maps `(p, sA, sB)`. -/
def GeneralizedCUR.HasDistinctIndices {m d n k : ℕ} (G : GeneralizedCUR m d n k) : Prop :=
  Function.Injective G.p ∧ Function.Injective G.sA ∧ Function.Injective G.sB

/-- Definitional expansion of `GeneralizedCUR.HasDistinctIndices`. -/
theorem GeneralizedCUR.hasDistinctIndices_def {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.HasDistinctIndices ↔
      Function.Injective G.p ∧ Function.Injective G.sA ∧ Function.Injective G.sB := by rfl

@[simp, grind =]
theorem GeneralizedCUR.hasDistinctIndices_iff {m d n k : ℕ} (G : GeneralizedCUR m d n k) :
    G.HasDistinctIndices ↔
      Function.Injective G.p ∧ Function.Injective G.sA ∧ Function.Injective G.sB := by rfl

/-- Construct a `GeneralizedCUR` factorization from `(p, sA, sB)` using the Moore–Penrose
optimal middle matrices `curMiddleMatrix`. -/
noncomputable def GeneralizedCUR.withPinvMiddle {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    GeneralizedCUR m d n k :=
  ⟨p, sA, sB,
    curMiddleMatrix A (A * deimSelectionMatrix p) ((deimSelectionMatrix sA)ᵀ * A),
    curMiddleMatrix B (B * deimSelectionMatrix p) ((deimSelectionMatrix sB)ᵀ * B)⟩

/-- Definitional expansion of `GeneralizedCUR.withPinvMiddle`. -/
theorem GeneralizedCUR.withPinvMiddle_def {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    GeneralizedCUR.withPinvMiddle p sA sB A B =
      ⟨p, sA, sB,
        curMiddleMatrix A (A * deimSelectionMatrix p) ((deimSelectionMatrix sA)ᵀ * A),
        curMiddleMatrix B (B * deimSelectionMatrix p) ((deimSelectionMatrix sB)ᵀ * B)⟩ := by rfl

@[simp, grind =]
theorem GeneralizedCUR.withPinvMiddle_p {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    (GeneralizedCUR.withPinvMiddle p sA sB A B).p = p := by rfl

@[simp, grind =]
theorem GeneralizedCUR.withPinvMiddle_sA {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    (GeneralizedCUR.withPinvMiddle p sA sB A B).sA = sA := by rfl

@[simp, grind =]
theorem GeneralizedCUR.withPinvMiddle_sB {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    (GeneralizedCUR.withPinvMiddle p sA sB A B).sB = sB := by rfl

@[simp, grind =]
theorem GeneralizedCUR.withPinvMiddle_mA {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    (GeneralizedCUR.withPinvMiddle p sA sB A B).mA =
      curMiddleMatrix A (A * deimSelectionMatrix p) ((deimSelectionMatrix sA)ᵀ * A) := by rfl

@[simp, grind =]
theorem GeneralizedCUR.withPinvMiddle_mB {m d n k : ℕ}
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    (GeneralizedCUR.withPinvMiddle p sA sB A B).mB =
      curMiddleMatrix B (B * deimSelectionMatrix p) ((deimSelectionMatrix sB)ᵀ * B) := by rfl

/-- **Gram-inverse closed form for `curMiddleMatrix`**: when `C_A` has full column rank and `R_A`
has full row rank, `curMiddleMatrix A C_A R_A = (C_Aᵀ * C_A)⁻¹ * C_Aᵀ * A * R_Aᵀ * (R_A * R_Aᵀ)⁻¹`.
-/
theorem gcur_middle_gram_inv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C_A : Matrix (Fin m) (Fin k) ℝ} {R_A : Matrix (Fin k) (Fin n) ℝ}
    (hC : Function.Injective C_A.mulVec) (hR : Function.Injective R_A.vecMul) :
    curMiddleMatrix A C_A R_A = (C_Aᵀ * C_A)⁻¹ * C_Aᵀ * A * R_Aᵀ * (R_A * R_Aᵀ)⁻¹ :=
  curMiddleMatrix_eq_gram_inv A hC hR

section MiddleOptimality

open scoped Matrix.Norms.Frobenius

/-- **Frobenius optimality of the GCUR middle matrix**: for fixed `C_A` and `R_A`,
`curMiddleMatrix A C_A R_A` minimizes `‖A - C_A * M * R_A‖` in Frobenius norm over all `M`, and in
particular `GeneralizedCUR.withPinvMiddle` is Frobenius-optimal for both `A` and `B`. -/
theorem gcur_middle_frobenius_opt {m d n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin k → Fin n) (sA : Fin k → Fin m) (sB : Fin k → Fin d)
    (M_A M_B : Matrix (Fin k) (Fin k) ℝ) :
    (∀ (C_A : Matrix (Fin m) (Fin k) ℝ) (R_A : Matrix (Fin k) (Fin n) ℝ),
      ‖A - C_A * curMiddleMatrix A C_A R_A * R_A‖ ≤ ‖A - C_A * M_A * R_A‖) ∧
    ‖A - (GeneralizedCUR.withPinvMiddle p sA sB A B).approxA A‖ ≤
      ‖A - (A * deimSelectionMatrix p) * M_A * ((deimSelectionMatrix sA)ᵀ * A)‖ ∧
    ‖B - (GeneralizedCUR.withPinvMiddle p sA sB A B).approxB B‖ ≤
      ‖B - (B * deimSelectionMatrix p) * M_B * ((deimSelectionMatrix sB)ᵀ * B)‖ := by
  refine ⟨fun C_A R_A ↦ frobenius_norm_sub_curMiddleMatrix_le A C_A R_A M_A, ?_, ?_⟩
  · rw [GeneralizedCUR.approxA_eq, GeneralizedCUR.selP_def, GeneralizedCUR.selSA_def,
      GeneralizedCUR.withPinvMiddle_p, GeneralizedCUR.withPinvMiddle_sA,
      GeneralizedCUR.withPinvMiddle_mA]
    exact frobenius_norm_sub_curMiddleMatrix_le A _ _ M_A
  · rw [GeneralizedCUR.approxB_eq, GeneralizedCUR.selP_def, GeneralizedCUR.selSB_def,
      GeneralizedCUR.withPinvMiddle_p, GeneralizedCUR.withPinvMiddle_sB,
      GeneralizedCUR.withPinvMiddle_mB]
    exact frobenius_norm_sub_curMiddleMatrix_le B _ _ M_B

end MiddleOptimality

/-- **Sequential spectral 2-norm optimality**: projecting `A` onto `Range(C_A)` via
`C_A * (C_A.pinv * A)` and then projecting the result onto the row space of `R_A` yields
`C_A * curMiddleMatrix A C_A R_A * R_A`, with both steps optimal in spectral 2-norm. -/
theorem gcur_middle_seq_spectral_opt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C_A : Matrix (Fin m) (Fin k) ℝ) (R_A : Matrix (Fin k) (Fin n) ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) :
    (C_A * (C_A.pinv * A)) * (R_A.pinv * R_A) = C_A * curMiddleMatrix A C_A R_A * R_A ∧
      spectralNorm ((1 - C_A * C_A.pinv) * A) ≤ spectralNorm (A - C_A * X) ∧
      spectralNorm ((C_A * (C_A.pinv * A)) * (1 - R_A.pinv * R_A)) ≤
        spectralNorm (C_A * (C_A.pinv * A) - Y * R_A) := by
  refine ⟨?_, spectralNorm_one_sub_mul_pinv_mul_le A C_A X,
    spectralNorm_mul_one_sub_pinv_mul_le (C_A * (C_A.pinv * A)) R_A Y⟩
  rw [curMiddleMatrix_def]
  simp only [Matrix.mul_assoc]

/-- **Submatrix-inverse CUR interpolation**: when `Sᵀ * A * P` is invertible for
`P = deimSelectionMatrix p` and `S = deimSelectionMatrix s`, `Sᵀ * A * P = A.submatrix s p` and
`M_sub = (Sᵀ * A * P)⁻¹` satisfies exact column and row interpolation on `A * P` and `Sᵀ * A`. -/
theorem gcur_submatrix_inv_cur_interp {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin k → Fin n) (s : Fin k → Fin m)
    (hInv : IsUnit ((deimSelectionMatrix s)ᵀ * A * deimSelectionMatrix p)) :
    let P := deimSelectionMatrix p
    let S := deimSelectionMatrix s
    let M_sub := (Sᵀ * A * P)⁻¹
    Sᵀ * A * P = A.submatrix s p ∧
      (A * P) * M_sub * (Sᵀ * A) * P = A * P ∧
      Sᵀ * ((A * P) * M_sub * (Sᵀ * A)) = Sᵀ * A := by
  intro P S M_sub
  have hdet : IsUnit (Sᵀ * A * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  refine ⟨?_, ?_, ?_⟩
  · rw [show Sᵀ * A * P = ((deimSelectionMatrix s)ᵀ * A) * deimSelectionMatrix p from rfl,
      transpose_deimSelectionMatrix_mul, mul_deimSelectionMatrix_eq_submatrix,
      Matrix.submatrix_submatrix]
    rfl
  · calc (A * P) * M_sub * (Sᵀ * A) * P
        = (A * P) * (M_sub * (Sᵀ * A * P)) := by simp only [Matrix.mul_assoc]
      _ = A * P := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  · calc Sᵀ * ((A * P) * M_sub * (Sᵀ * A))
        = ((Sᵀ * A * P) * M_sub) * (Sᵀ * A) := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-! ### 3. Generalized Interpolative Decomposition (`\eqref{eq:ID}`) -/

section GeneralizedID

/-- Column generalized interpolative decomposition `C * (C.pinv * A)`. -/
noncomputable def gcurColID {m n k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) : Matrix m n ℝ :=
  C * (C.pinv * A)

/-- Definitional expansion of `gcurColID`. -/
theorem gcurColID_def {m n k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) :
    gcurColID A C = C * (C.pinv * A) := by rfl

@[simp, grind =]
theorem gcurColID_apply {m n k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) (i : m) (j : n) :
    gcurColID A C i j = (C * (C.pinv * A)) i j := by rfl

@[simp, grind =]
theorem gcurColID_zero_left {m n k : Type*} [Fintype m] [Fintype k]
    (C : Matrix m k ℝ) : gcurColID (0 : Matrix m n ℝ) C = 0 := by
  simp [gcurColID_def]

@[simp, grind =]
theorem gcurColID_zero_right {m n k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) : gcurColID A (0 : Matrix m k ℝ) = 0 := by
  simp [gcurColID_def]

/-- Row generalized interpolative decomposition `(A * R.pinv) * R`. -/
noncomputable def gcurRowID {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix k n ℝ) : Matrix m n ℝ :=
  (A * R.pinv) * R

/-- Definitional expansion of `gcurRowID`. -/
theorem gcurRowID_def {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix k n ℝ) :
    gcurRowID A R = (A * R.pinv) * R := by rfl

@[simp, grind =]
theorem gcurRowID_apply {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix k n ℝ) (i : m) (j : n) :
    gcurRowID A R i j = ((A * R.pinv) * R) i j := by rfl

@[simp, grind =]
theorem gcurRowID_zero_left {m n k : Type*} [Fintype n] [Fintype k]
    (R : Matrix k n ℝ) : gcurRowID (0 : Matrix m n ℝ) R = 0 := by
  simp [gcurRowID_def]

@[simp, grind =]
theorem gcurRowID_zero_right {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) : gcurRowID A (0 : Matrix k n ℝ) = 0 := by
  simp [gcurRowID_def]

/-- Exact column reproduction: `C * (C.pinv * C) = C`. -/
theorem gcurColID_self {m k : Type*} [Fintype m] [Fintype k] (C : Matrix m k ℝ) :
    gcurColID C C = C := by
  rw [gcurColID_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Exact row reproduction: `(R * R.pinv) * R = R`. -/
theorem gcurRowID_self {n k : Type*} [Fintype n] [Fintype k] (R : Matrix k n ℝ) :
    gcurRowID R R = R := by
  rw [gcurRowID_def, mul_pinv_mul_self]

section IDFrobenius

open scoped Matrix.Norms.Frobenius

/-- **Column ID Frobenius optimality**: `C.pinv * A` minimizes `‖A - C * X‖_F` over all
`X : Matrix k n ℝ`, with exact Pythagorean splitting. -/
theorem gcurColID_frobenius_opt {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) (X : Matrix k n ℝ) :
    ‖A - C * X‖ ^ 2 = ‖A - gcurColID A C‖ ^ 2 + ‖C * (C.pinv * A - X)‖ ^ 2 ∧
      ‖A - gcurColID A C‖ ≤ ‖A - C * X‖ := by
  let E := A - gcurColID A C
  let D := C * (C.pinv * A - X)
  have hsplit : A - C * X = E + D := by
    simp only [E, D, gcurColID_def, Matrix.mul_sub]
    abel
  have hCtE : Cᵀ * E = 0 := by
    have hC : Cᵀ * (C * C.pinv) = Cᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        conjTranspose_mul_self_mul_pinv C
    rw [show E = A - C * (C.pinv * A) from rfl, Matrix.mul_sub,
      show Cᵀ * (C * (C.pinv * A)) = (Cᵀ * (C * C.pinv)) * A by simp only [Matrix.mul_assoc],
      hC, sub_self]
  have horth : ⟪E, D⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    have hEtC : Eᵀ * C = 0 := by
      have h0 := congrArg Matrix.transpose hCtE
      simpa only [transpose_mul, transpose_transpose, transpose_zero] using h0
    rw [show Eᵀ * D = (Eᵀ * C) * (C.pinv * A - X) by simp only [D, Matrix.mul_assoc],
      hEtC, Matrix.zero_mul, Matrix.trace_zero]
  have hsq : ‖A - C * X‖ ^ 2 = ‖A - gcurColID A C‖ ^ 2 + ‖C * (C.pinv * A - X)‖ ^ 2 := by
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero E D horth]
  refine ⟨hsq, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [hsq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma gcur_frobenius_norm_transpose {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  rfl

/-- **Row ID Frobenius optimality**: `A * R.pinv` minimizes `‖A - Y * R‖_F` over all
`Y : Matrix m k ℝ`, with exact Pythagorean splitting. -/
theorem gcurRowID_frobenius_opt {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix k n ℝ) (Y : Matrix m k ℝ) :
    ‖A - Y * R‖ ^ 2 = ‖A - gcurRowID A R‖ ^ 2 + ‖(A * R.pinv - Y) * R‖ ^ 2 ∧
      ‖A - gcurRowID A R‖ ≤ ‖A - Y * R‖ := by
  have hRt : (Rᵀ).pinv = (R.pinv)ᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial (A := R), pinv_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hcol := gcurColID_frobenius_opt Aᵀ Rᵀ Yᵀ
  have hsub1 : Aᵀ - Rᵀ * Yᵀ = (A - Y * R)ᵀ := by rw [transpose_sub, transpose_mul]
  have hsub2 : Aᵀ - gcurColID Aᵀ Rᵀ = (A - gcurRowID A R)ᵀ := by
    rw [gcurColID_def, gcurRowID_def, hRt, transpose_sub, transpose_mul, transpose_mul]
  have hsub3 : Rᵀ * ((Rᵀ).pinv * Aᵀ - Yᵀ) = ((A * R.pinv - Y) * R)ᵀ := by
    rw [hRt, transpose_mul, transpose_sub, transpose_mul]
  rw [hsub1, hsub2, hsub3, gcur_frobenius_norm_transpose (A - Y * R),
    gcur_frobenius_norm_transpose (A - gcurRowID A R),
    gcur_frobenius_norm_transpose ((A * R.pinv - Y) * R)] at hcol
  exact hcol

end IDFrobenius

/-- **Column ID spectral optimality**:
`spectralNorm (A - gcurColID A C) ≤ spectralNorm (A - C * X)`. -/
theorem gcurColID_spectral_opt {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℝ) (C : Matrix m k ℝ) (X : Matrix k n ℝ) :
    spectralNorm (A - gcurColID A C) ≤ spectralNorm (A - C * X) := by
  classical
  have hdiff : A - gcurColID A C = (1 - C * C.pinv) * A := by
    rw [gcurColID_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [hdiff]
  exact spectralNorm_one_sub_mul_pinv_mul_le A C X

/-- **Row ID spectral optimality**:
`spectralNorm (A - gcurRowID A R) ≤ spectralNorm (A - Y * R)`. -/
theorem gcurRowID_spectral_opt {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℝ) (R : Matrix k n ℝ) (Y : Matrix m k ℝ) :
    spectralNorm (A - gcurRowID A R) ≤ spectralNorm (A - Y * R) := by
  have hdiff : A - gcurRowID A R = A * (1 - R.pinv * R) := by
    rw [gcurRowID_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hdiff]
  exact spectralNorm_mul_one_sub_pinv_mul_le A R Y

/-- Exact column interpolation for `gcurColID`: for `P = deimSelectionMatrix p` and `C = A * P`,
`gcurColID A C * P = C` unconditionally, and when `C` has full column rank `C.pinv * C = 1`,
the interpolative factor `C.pinv * A` extracts the `k × k` identity on the columns indexed by
`p`. -/
theorem gcurColID_mul_deimSelectionMatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin k → Fin n) :
    let P := deimSelectionMatrix p
    let C := A * P
    gcurColID A C * P = C ∧
      (Function.Injective C.mulVec →
        C.pinv * C = 1 ∧ (C.pinv * A) * P = 1 ∧ (C.pinv * A).submatrix id p = 1) := by
  intro P C
  refine ⟨?_, fun hC ↦ ?_⟩
  · calc gcurColID A C * P = C * (C.pinv * (A * P)) := by
          rw [gcurColID_def]; simp only [Matrix.mul_assoc]
      _ = C := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  · have hunit : IsUnit (Cᵀ * C) :=
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective C).mpr hC
    have hpinv : C.pinv * C = 1 := by
      rw [pinv_eq_of_mulVec_injective hC, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
    have hM : (C.pinv * A) * P = 1 := by rw [Matrix.mul_assoc]; exact hpinv
    refine ⟨hpinv, hM, ?_⟩
    rwa [← mul_deimSelectionMatrix_eq_submatrix (C.pinv * A) p]

/-- Exact row interpolation for `gcurRowID`: for `S = deimSelectionMatrix s` and `R = Sᵀ * A`,
`Sᵀ * gcurRowID A R = R` unconditionally, and when `R` has full row rank `R.pinv * R` has
right inverse `R * R.pinv = 1`, so `Sᵀ * (A * R.pinv) = 1` on the rows indexed by `s`. -/
theorem transpose_deimSelectionMatrix_mul_gcurRowID {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin k → Fin m) :
    let S := deimSelectionMatrix s
    let R := Sᵀ * A
    Sᵀ * gcurRowID A R = R ∧
      (Function.Injective R.vecMul →
        R * R.pinv = 1 ∧ Sᵀ * (A * R.pinv) = 1 ∧ (A * R.pinv).submatrix s id = 1) := by
  intro S R
  refine ⟨?_, fun hR ↦ ?_⟩
  · calc Sᵀ * gcurRowID A R = (Sᵀ * A) * R.pinv * R := by
          rw [gcurRowID_def]; simp only [Matrix.mul_assoc]
      _ = R := mul_pinv_mul_self R
  · have hunit : IsUnit (R * Rᵀ) :=
      (isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mpr hR
    have hpinv : R * R.pinv = 1 := by
      rw [pinv_eq_of_vecMul_injective hR, conjTranspose_eq_transpose_of_trivial,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
    have hM : Sᵀ * (A * R.pinv) = 1 := by rw [← Matrix.mul_assoc]; exact hpinv
    refine ⟨hpinv, hM, ?_⟩
    rwa [← transpose_deimSelectionMatrix_mul s (A * R.pinv)]

section PairID

open scoped Matrix.Norms.Frobenius

/-- **Simultaneous Generalized Interpolative Decomposition**: for any `G : GeneralizedCUR m d n k`,
`gcurColID A (G.colA A)` and `gcurColID B (G.colB B)` (resp. `gcurRowID A (G.rowA A)` and
`gcurRowID B (G.rowB B)`) simultaneously minimize the Frobenius-norm approximation errors over all
`k × n` (resp. `m × k` and `d × k`) factor matrices while preserving the selected columns (resp.
rows). -/
theorem gcur_id_pair {m d n k : ℕ} (G : GeneralizedCUR m d n k)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (X_A X_B : Matrix (Fin k) (Fin n) ℝ)
    (Y_A : Matrix (Fin m) (Fin k) ℝ) (Y_B : Matrix (Fin d) (Fin k) ℝ) :
    ‖A - gcurColID A (G.colA A)‖ ≤ ‖A - G.colA A * X_A‖ ∧
      ‖B - gcurColID B (G.colB B)‖ ≤ ‖B - G.colB B * X_B‖ ∧
      ‖A - gcurRowID A (G.rowA A)‖ ≤ ‖A - Y_A * G.rowA A‖ ∧
      ‖B - gcurRowID B (G.rowB B)‖ ≤ ‖B - Y_B * G.rowB B‖ ∧
      gcurColID A (G.colA A) * G.selP = G.colA A ∧
      gcurColID B (G.colB B) * G.selP = G.colB B ∧
      G.selSAᵀ * gcurRowID A (G.rowA A) = G.rowA A ∧
      G.selSBᵀ * gcurRowID B (G.rowB B) = G.rowB B := by
  refine ⟨(gcurColID_frobenius_opt A (G.colA A) X_A).2,
    (gcurColID_frobenius_opt B (G.colB B) X_B).2,
    (gcurRowID_frobenius_opt A (G.rowA A) Y_A).2,
    (gcurRowID_frobenius_opt B (G.rowB B) Y_B).2,
    ?_, ?_, ?_, ?_⟩
  · simpa only [GeneralizedCUR.colA_def, GeneralizedCUR.selP_def] using
      (gcurColID_mul_deimSelectionMatrix A G.p).1
  · simpa only [GeneralizedCUR.colB_def, GeneralizedCUR.selP_def] using
      (gcurColID_mul_deimSelectionMatrix B G.p).1
  · simpa only [GeneralizedCUR.rowA_def, GeneralizedCUR.selSA_def] using
      (transpose_deimSelectionMatrix_mul_gcurRowID A G.sA).1
  · simpa only [GeneralizedCUR.rowB_def, GeneralizedCUR.selSB_def] using
      (transpose_deimSelectionMatrix_mul_gcurRowID B G.sB).1

end PairID

end GeneralizedID

end GcurStructure

/-! ### 4. DEIM-Type GCUR Algorithm (``) -/

section DeimGcurAlgorithm

/-- **DEIM-guided Generalized CUR decomposition**: given a reduced Van Loan GSVD `D` of `(A, B)`
and `hk : k ≤ n`, select column indices `p` from `leadingCols hk D.Y`, row indices `sA` from
`leadingCols hk D.U`, and row indices `sB` from `leadingCols hk D.V` via deterministic greedy DEIM,
and assemble the Moore–Penrose middle matrices `M_A, M_B` via `GeneralizedCUR.withPinvMiddle`. -/
noncomputable def deimGCUR {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) : GeneralizedCUR m d n k :=
  GeneralizedCUR.withPinvMiddle
    (deimDetIndices (leadingCols hk D.Y))
    (deimDetIndices (leadingCols hk D.U))
    (deimDetIndices (leadingCols hk D.V))
    A B

/-- Definitional expansion of `deimGCUR`. -/
theorem deimGCUR_def {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    deimGCUR D hk A B =
      GeneralizedCUR.withPinvMiddle
        (deimDetIndices (leadingCols hk D.Y))
        (deimDetIndices (leadingCols hk D.U))
        (deimDetIndices (leadingCols hk D.V))
        A B := by rfl

@[simp, grind =]
theorem deimGCUR_p {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    (deimGCUR D hk A B).p = deimDetIndices (leadingCols hk D.Y) := by rfl

@[simp, grind =]
theorem deimGCUR_sA {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    (deimGCUR D hk A B).sA = deimDetIndices (leadingCols hk D.U) := by rfl

@[simp, grind =]
theorem deimGCUR_sB {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    (deimGCUR D hk A B).sB = deimDetIndices (leadingCols hk D.V) := by rfl

@[simp, grind =]
theorem deimGCUR_mA {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    (deimGCUR D hk A B).mA =
      curMiddleMatrix A (A * deimSelectionMatrix (deimDetIndices (leadingCols hk D.Y)))
        ((deimSelectionMatrix (deimDetIndices (leadingCols hk D.U)))ᵀ * A) := by rfl

@[simp, grind =]
theorem deimGCUR_mB {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    (deimGCUR D hk A B).mB =
      curMiddleMatrix B (B * deimSelectionMatrix (deimDetIndices (leadingCols hk D.Y)))
        ((deimSelectionMatrix (deimDetIndices (leadingCols hk D.V)))ᵀ * B) := by rfl

private lemma linearIndependent_col_leadingCols_of_mulVec_injective {p n k : ℕ}
    {M : Matrix (Fin p) (Fin n) ℝ} (hM : Function.Injective M.mulVec) (hk : k ≤ n) :
    LinearIndependent ℝ (leadingCols hk M).col := by
  have hcol : (leadingCols hk M).col = M.col ∘ Fin.castLE hk := by
    ext j i
    simp [leadingCols_apply]
  rw [hcol]
  exact (Matrix.mulVec_injective_iff.mp hM).comp (Fin.castLE hk) (Fin.castLE_injective hk)

/-- **Soundness of `deimGCUR`**: if `D.IsGSVD A B` and `hk : k ≤ n`, then `G := deimGCUR D hk A B`
satisfies `G.HasDistinctIndices`, renders `G.selPᵀ * Y_k`, `G.selSAᵀ * U_k`, and `G.selSBᵀ * V_k`
invertible, and preserves invertibility `IsUnit (Q_kᵀ * P)` for every alternative basis `Q_k` with
`Y_k = Q_k * T_k` and `IsUnit T_k`. -/
theorem gcur_deimGCUR_spec {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k ≤ n) :
    let G := deimGCUR D hk A B
    G.HasDistinctIndices ∧
      IsUnit (G.selPᵀ * leadingCols hk D.Y) ∧
      IsUnit (G.selSAᵀ * leadingCols hk D.U) ∧
      IsUnit (G.selSBᵀ * leadingCols hk D.V) ∧
      (∀ (Q_k : Matrix (Fin n) (Fin k) ℝ) (T_k : Matrix (Fin k) (Fin k) ℝ),
        leadingCols hk D.Y = Q_k * T_k → IsUnit T_k → IsUnit (Q_kᵀ * G.selP)) := by
  intro G
  have hY_li : LinearIndependent ℝ (leadingCols hk D.Y).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective
      (Matrix.mulVec_injective_of_isUnit h.isUnit_Y) hk
  have hU_li : LinearIndependent ℝ (leadingCols hk D.U).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective h.1.mulVec_injective hk
  have hV_li : LinearIndependent ℝ (leadingCols hk D.V).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective h.2.1.mulVec_injective hk
  have hp_inj : Function.Injective G.p := by
    rw [deimGCUR_p]; exact deimDetIndices_injective hY_li
  have hsA_inj : Function.Injective G.sA := by
    rw [deimGCUR_sA]; exact deimDetIndices_injective hU_li
  have hsB_inj : Function.Injective G.sB := by
    rw [deimGCUR_sB]; exact deimDetIndices_injective hV_li
  have hP_unit : IsUnit (G.selPᵀ * leadingCols hk D.Y) := by
    rw [GeneralizedCUR.selP_def, deimGCUR_p]
    exact isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices hY_li
  have hSA_unit : IsUnit (G.selSAᵀ * leadingCols hk D.U) := by
    rw [GeneralizedCUR.selSA_def, deimGCUR_sA]
    exact isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices hU_li
  have hSB_unit : IsUnit (G.selSBᵀ * leadingCols hk D.V) := by
    rw [GeneralizedCUR.selSB_def, deimGCUR_sB]
    exact isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices hV_li
  refine ⟨GeneralizedCUR.hasDistinctIndices_iff G |>.mpr ⟨hp_inj, hsA_inj, hsB_inj⟩,
    hP_unit, hSA_unit, hSB_unit, fun Q_k T_k hQT hT ↦ ?_⟩
  obtain ⟨hPQ, -⟩ := deimProj_eq_of_eq_mul hQT hT hP_unit
  rw [Matrix.isUnit_iff_isUnit_det] at hPQ ⊢
  rwa [← det_transpose, transpose_mul, transpose_transpose]

/-- **Stepwise greedy recurrence for `deimGCUR`**: the three index arrays `p, sA, sB` of
`deimGCUR D hk A B` satisfy the three parallel deterministic DEIM greedy recurrences on
`leadingCols hk D.Y`, `leadingCols hk D.U`, and `leadingCols hk D.V`. -/
theorem gcur_alg2_deim_gcur_recurrence {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    (D : VanLoanGSVD m d n) (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) :
    let G := deimGCUR D hk A B
    (∀ hk0 : 0 < k,
      G.p ⟨0, hk0⟩ = deimSmallestArgmax (fun i ↦ D.Y i (Fin.castLE hk ⟨0, hk0⟩)) ∧
      G.sA ⟨0, hk0⟩ = deimSmallestArgmax (fun i ↦ D.U i (Fin.castLE hk ⟨0, hk0⟩)) ∧
      G.sB ⟨0, hk0⟩ = deimSmallestArgmax (fun i ↦ D.V i (Fin.castLE hk ⟨0, hk0⟩))) ∧
    (∀ (j : ℕ) (hj : j + 1 < k),
      G.p ⟨j + 1, hj⟩ = deimSmallestArgmax
        (deimResidual (deimPrefixMatrix (leadingCols hk D.Y) (j + 1) hj.le)
          (deimDetIndicesPrefix (leadingCols hk D.Y) (j + 1) hj.le)
          (fun i ↦ leadingCols hk D.Y i ⟨j + 1, hj⟩)) ∧
      G.sA ⟨j + 1, hj⟩ = deimSmallestArgmax
        (deimResidual (deimPrefixMatrix (leadingCols hk D.U) (j + 1) hj.le)
          (deimDetIndicesPrefix (leadingCols hk D.U) (j + 1) hj.le)
          (fun i ↦ leadingCols hk D.U i ⟨j + 1, hj⟩)) ∧
      G.sB ⟨j + 1, hj⟩ = deimSmallestArgmax
        (deimResidual (deimPrefixMatrix (leadingCols hk D.V) (j + 1) hj.le)
          (deimDetIndicesPrefix (leadingCols hk D.V) (j + 1) hj.le)
          (fun i ↦ leadingCols hk D.V i ⟨j + 1, hj⟩))) := by
  intro G
  have hY := gcur_alg1_deim_recurrence (leadingCols hk D.Y)
  have hU := gcur_alg1_deim_recurrence (leadingCols hk D.U)
  have hV := gcur_alg1_deim_recurrence (leadingCols hk D.V)
  refine ⟨fun hk0 ↦ ⟨?_, ?_, ?_⟩, fun j hj ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [G, deimGCUR_p, leadingCols_apply] using hY.1 hk0
  · simpa only [G, deimGCUR_sA, leadingCols_apply] using hU.1 hk0
  · simpa only [G, deimGCUR_sB, leadingCols_apply] using hV.1 hk0
  · simpa only [G, deimGCUR_p] using hY.2 j hj
  · simpa only [G, deimGCUR_sA] using hU.2 j hj
  · simpa only [G, deimGCUR_sB] using hV.2 j hj

end DeimGcurAlgorithm

end Papers.arxiv_2107_03126
