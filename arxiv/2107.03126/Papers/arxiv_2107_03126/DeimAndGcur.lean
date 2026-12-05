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
# Quotient SVD Equivalence and DEIM-GCUR Comparison

Formalization of Proposition 4.2 (``, lines 373–382) and the `Fin 2` non-vacuity
witness for `GeneralizedCUR` and `deimGCUR` in Section 4.1 (``) of Perfect Y.
Gidisu and Michiel E. Hochstenbach, *A Generalized CUR decomposition for matrix pairs*
(`gcur.tex`, `arXiv:2107.03126`), inside
`namespace Papers.arxiv_2107_03126`.

## Main declarations

- **Non-vacuity `Fin 2` witness for `GeneralizedCUR` and `deimGCUR`**:
  `Papers.arxiv_2107_03126.gcur_deimGCUR_witness_fin_two`.
- **Comparison with CUR of `A * B⁺`, `A * B⁻¹`, and `A` (Proposition 4.2, ``)**:
  `Papers.arxiv_2107_03126.gcur_exists_sign_col_eq_of_orderedThinSVD_mul_pinv_right`,
  `Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_fullRank`,
  `Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_isUnit_sq`,
  `Papers.arxiv_2107_03126.gcur_pp3_p_eq_of_one`,
  `Papers.arxiv_2107_03126.gcur_pp3_eq_cur_of_one`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_fullRank`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_isUnit_sq`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_eq_cur_of_one`.

## Source correspondence

Corresponds to `gcur.tex` (`arXiv:2107.03126`), Section 4.1:
- Algorithm 4.1 (``, lines 411–441) concrete `Fin 2` witness:
  `Papers.arxiv_2107_03126.gcur_deimGCUR_witness_fin_two`.
- Proposition 4.2 (``, lines 373–382):
  `Papers.arxiv_2107_03126.gcur_exists_sign_col_eq_of_orderedThinSVD_mul_pinv_right`,
  `Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_fullRank`,
  `Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_isUnit_sq`,
  `Papers.arxiv_2107_03126.gcur_pp3_p_eq_of_one`,
  `Papers.arxiv_2107_03126.gcur_pp3_eq_cur_of_one`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_fullRank`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_isUnit_sq`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_eq_cur_of_one`.

## Formalization Notes

- **`gcur.tex:374` (Proposition 4.2 ``, repeated singular values within the top `k`)**:
  the proposition compares `deimGCUR` against the DEIM-CUR decomposition of `A B⁻¹` (or `A B⁺`
  or `A`). While the GSVD-induced compact SVD `S_ind := ⟨D.U, γ / σ, D.V⟩` always matches the
  DEIM indices unconditionally (`Papers.arxiv_2107_03126.gcur_pp3_induced_svd_fullRank`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_isUnit_sq`,
  `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_eq_cur_of_one`), comparing against an
  *arbitrary* independent ordered thin SVD `S` when two of the top `k` singular values coincide
  can change the DEIM indices even when `ψ_k > ψ_{k+1}`
  (`Papers.arxiv_2107_03126.errata_pp3_repeated_singular_values_counterexample`).
- **`gcur.tex:381` (row/column label swap in Proposition 4.2 proof)**: the final sentence of the
  proof of Proposition 4.2 (``) writes that `s_A` and `s_B` correspond to the selected
  column and row indices of `A B⁺`, respectively. Since `A B⁺ = U (Γ Σ⁻¹) Vᵀ`
  (`Matrix.VanLoanGSVD.IsGSVD.mul_pinv_right_eq`), `U` yields the row indices `s_A` and `V` yields
  the column indices `s_B` (`Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_fullRank`), matching
  lines 374 and 377.
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Non-Vacuity `Fin 2` Witness for `GeneralizedCUR` and `deimGCUR` -/

section WitnessFinTwo

private lemma linearIndependent_col_leadingCols_of_mulVec_injective {p n k : ℕ}
    {M : Matrix (Fin p) (Fin n) ℝ} (hM : Function.Injective M.mulVec) (hk : k ≤ n) :
    LinearIndependent ℝ (leadingCols hk M).col := by
  have hcol : (leadingCols hk M).col = M.col ∘ Fin.castLE hk := by
    ext j i
    simp [leadingCols_apply]
  rw [hcol]
  exact (Matrix.mulVec_injective_iff.mp hM).comp (Fin.castLE hk) (Fin.castLE_injective hk)

private lemma fin_two_gcur_witness_gsvd :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let yvec : Fin 2 → ℝ := ![Real.sqrt 5, Real.sqrt 2]
    let xvec : Fin 2 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let γ : Fin 2 → ℝ := ![2 / Real.sqrt 5, 1 / Real.sqrt 2]
    let σ : Fin 2 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let D : VanLoanGSVD 2 2 2 := ⟨1, 1, Matrix.diagonal xvec, γ, σ⟩
    D.IsGSVD A B ∧ D.Y = Matrix.diagonal yvec := by
  intro A B yvec xvec γ σ D
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h5_ne : Real.sqrt 5 ≠ 0 := h5_pos.ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal xvec
  let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal yvec
  have hXY : X₀ * Y₀ = 1 ∧ Y₀ * X₀ = 1 := ⟨by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i
      fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne], by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i
      fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne]⟩
  have hY_eq : D.Yᵀ = Y₀ := by
    rw [VanLoanGSVD.transpose_Y]; exact Matrix.inv_eq_right_inv hXY.1
  have hY_val : D.Y = Y₀ := by
    have ht := congrArg Matrix.transpose hY_eq
    rwa [Matrix.transpose_transpose,
      show Y₀ᵀ = Y₀ from Matrix.diagonal_transpose yvec] at ht
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by
    have hγ0 : 2 / Real.sqrt 5 ≤ 1 := (div_le_one h5_pos).mpr <| by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h12 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one h2_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i
    · exact ⟨by change 0 ≤ 2 / Real.sqrt 5; positivity, hγ0⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h12⟩
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by
    have hσ0 : 1 / Real.sqrt 5 ≤ 1 := (div_le_one h5_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h12 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one h2_pos).mpr <| by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 5; positivity, hσ0⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h12⟩
  have hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · change (2 / Real.sqrt 5) ^ 2 + (1 / Real.sqrt 5) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hsq5]; norm_num
    · change (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1
      rw [div_pow, one_pow, hsq2]; norm_num
  have hγ_lt : 1 / Real.sqrt 2 < 2 / Real.sqrt 5 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
  have hσ_lt : 1 / Real.sqrt 5 < 1 / Real.sqrt 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
  have hγ_anti : Antitone γ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [γ]
    · exact le_rfl
    · exact hγ_lt.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hσ_mono : Monotone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [σ]
    · exact le_rfl
    · exact hσ_lt.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hA_eq : A = D.U * D.gammaMat * D.Yᵀ := by
    rw [hY_eq]; change A = 1 * Matrix.diagonal γ * Y₀
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, γ, yvec, h5_ne, h2_ne]
  have hB_eq : B = D.V * D.sigmaMat * D.Yᵀ := by
    rw [hY_eq]; change B = 1 * Matrix.diagonal σ * Y₀
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, σ, yvec, h5_ne, h2_ne]
  exact ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
    ⟨⟨X₀, Y₀, hXY.1, hXY.2⟩, rfl⟩, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hA_eq, hB_eq⟩, hY_val⟩

/-- **Non-vacuity `Fin 2` witness for `GeneralizedCUR` and `deimGCUR`**: on the full-rank
`2 × 2` pair `A = diag(2, 1)`, `B = 1` and rank `k = 1`, `deimGCUR` constructs a concrete
`GeneralizedCUR 2 2 2 1` selecting index `0` in all three modes, with `mA = [1 / 2]`, `mB = 1`,
`approxA = diag(2, 0)`, and `approxB = diag(1, 0)`. -/
theorem gcur_deimGCUR_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ D : VanLoanGSVD 2 2 2, D.IsGSVD A B ∧
      let G : GeneralizedCUR 2 2 2 1 := deimGCUR D (by decide) A B
      G.HasDistinctIndices ∧
        G.p = (fun _ ↦ 0) ∧ G.sA = (fun _ ↦ 0) ∧ G.sB = (fun _ ↦ 0) ∧
        G.mA = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) ∧ G.mB = 1 ∧
        G.approxA A = Matrix.diagonal ![2, 0] ∧ G.approxB B = Matrix.diagonal ![1, 0] := by
  intro A B
  let yvec : Fin 2 → ℝ := ![Real.sqrt 5, Real.sqrt 2]
  let D : VanLoanGSVD 2 2 2 :=
    ⟨1, 1, Matrix.diagonal ![1 / Real.sqrt 5, 1 / Real.sqrt 2],
      ![2 / Real.sqrt 5, 1 / Real.sqrt 2], ![1 / Real.sqrt 5, 1 / Real.sqrt 2]⟩
  obtain ⟨hD, hY_val⟩ := fin_two_gcur_witness_gsvd
  have hY_eq : D.Y = Matrix.diagonal yvec := hY_val
  let G : GeneralizedCUR 2 2 2 1 := deimGCUR D (by decide) A B
  have hp_val : G.p = fun _ ↦ 0 := by
    funext j; rw [Subsingleton.elim j (⟨0, by decide⟩ : Fin 1)]
    rw [deimGCUR_p, (gcur_alg1_deim_recurrence (leadingCols (by decide) D.Y)).1 (by decide)]
    exact Fin.le_zero_iff.mp (deimSmallestArgmax_le_of_le _ fun i ↦ by
      rw [leadingCols_apply, hY_eq]
      fin_cases i <;> simp [yvec])
  have hsA_val : G.sA = fun _ ↦ 0 := by
    funext j; rw [Subsingleton.elim j (⟨0, by decide⟩ : Fin 1)]
    rw [deimGCUR_sA, (gcur_alg1_deim_recurrence (leadingCols (by decide) D.U)).1 (by decide)]
    exact Fin.le_zero_iff.mp (deimSmallestArgmax_le_of_le _ fun i ↦ by
      fin_cases i <;> simp [leadingCols_apply, D])
  have hsB_val : G.sB = fun _ ↦ 0 := by
    funext j; rw [Subsingleton.elim j (⟨0, by decide⟩ : Fin 1)]
    rw [deimGCUR_sB, (gcur_alg1_deim_recurrence (leadingCols (by decide) D.V)).1 (by decide)]
    exact Fin.le_zero_iff.mp (deimSmallestArgmax_le_of_le _ fun i ↦ by
      fin_cases i <;> simp [leadingCols_apply, D])
  have hCA_inj : Function.Injective (G.colA A).mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [mulVec, dotProduct, GeneralizedCUR.colA_apply, hp_val, A] at h0; linarith
  have hRA_inj : Function.Injective (G.rowA A).vecMul := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [vecMul, dotProduct, GeneralizedCUR.rowA_apply, hsA_val, A] at h0; linarith
  have hmA_eq : G.mA = curMiddleMatrix A (G.colA A) (G.rowA A) := by
    rw [deimGCUR_mA, GeneralizedCUR.colA_def, GeneralizedCUR.rowA_def,
      GeneralizedCUR.selP_def, GeneralizedCUR.selSA_def, deimGCUR_p, deimGCUR_sA]
  have hmA : G.mA = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    rw [hmA_eq, curMiddleMatrix_eq_gram_inv A hCA_inj hRA_inj]
    have hC_inv : ((G.colA A)ᵀ * G.colA A)⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedCUR.colA_apply, hp_val, A]; norm_num
    have hR_inv : (G.rowA A * (G.rowA A)ᵀ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedCUR.rowA_apply, hsA_val, A]; norm_num
    rw [hC_inv, hR_inv]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedCUR.colA_apply,
      GeneralizedCUR.rowA_apply, hp_val, hsA_val, A]; norm_num
  have hCB_inj : Function.Injective (G.colB B).mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp only [mulVec, dotProduct, GeneralizedCUR.colB_apply, Fin.sum_univ_one] at h0
    rw [hp_val] at h0
    simpa [B] using h0
  have hRB_inj : Function.Injective (G.rowB B).vecMul := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp only [vecMul, dotProduct, GeneralizedCUR.rowB_apply, Fin.sum_univ_one] at h0
    rw [hsB_val] at h0
    simpa [B] using h0
  have hmB_eq : G.mB = curMiddleMatrix B (G.colB B) (G.rowB B) := by
    rw [deimGCUR_mB, GeneralizedCUR.colB_def, GeneralizedCUR.rowB_def,
      GeneralizedCUR.selP_def, GeneralizedCUR.selSB_def, deimGCUR_p, deimGCUR_sB]
  have hmB : G.mB = 1 := by
    rw [hmB_eq, curMiddleMatrix_eq_gram_inv B hCB_inj hRB_inj]
    have hC1 : (G.colB B)ᵀ * G.colB B = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, transpose_apply, GeneralizedCUR.colB_apply, Fin.sum_univ_two]
      rw [hp_val]; simp [B]
    have hR1 : G.rowB B * (G.rowB B)ᵀ = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, transpose_apply, GeneralizedCUR.rowB_apply, Fin.sum_univ_two]
      rw [hsB_val]; simp [B]
    rw [hC1, hR1, inv_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, transpose_apply, GeneralizedCUR.colB_apply,
      GeneralizedCUR.rowB_apply, Fin.sum_univ_two]
    rw [hp_val, hsB_val]; simp [B]
  have happroxA : G.approxA A = Matrix.diagonal ![2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [GeneralizedCUR.approxA_apply, hp_val, hsA_val, hmA, A]
  have happroxB : G.approxB B = Matrix.diagonal ![1, 0] := by
    ext i j
    simp only [GeneralizedCUR.approxB_apply, Fin.sum_univ_one]
    rw [hp_val, hsB_val, hmB]
    fin_cases i <;> fin_cases j <;> simp [B]
  exact ⟨D, hD, (gcur_deimGCUR_spec hD (by decide)).1, hp_val, hsA_val, hsB_val, hmA, hmB,
    happroxA, happroxB⟩

end WitnessFinTwo

/-! ### 2. Proposition 4.2: Comparison with CUR of `A * B⁺`, `A * B⁻¹`, and `A` (``) -/

section PropositionFive

/-- **Singular-vector sign uniqueness for `A * B.pinv`**: given a reduced Van Loan GSVD `D` of
`(A, B)` with `n ≤ m`, `n ≤ d`, and `B.rank = n`, any ordered thin SVD `S` of `A * B.pinv`
matches the `j`-th columns of `D.U` and `D.V` up to a simultaneous sign `ε ∈ {1, -1}` whenever
`D.γ j > 0` and `D.γ j / D.σ j` is simple. -/
theorem gcur_exists_sign_col_eq_of_orderedThinSVD_mul_pinv_right {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hnm : n ≤ m) (hnd : n ≤ d) (hB : B.rank = n)
    {S : CompactSVD m d (min m d)} (hS : S.IsOrderedThinSVD (A * B.pinv))
    (j : Fin n) (hγ : 0 < D.γ j)
    (hsimple : ∀ i : Fin n, i ≠ j → D.γ i / D.σ i ≠ D.γ j / D.σ j) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ S.U i ⟨j.1, lt_of_lt_of_le j.2 (le_min hnm hnd)⟩) = ε • (fun i ↦ D.U i j) ∧
      (fun i ↦ S.V i ⟨j.1, lt_of_lt_of_le j.2 (le_min hnm hnd)⟩) = ε • (fun i ↦ D.V i j) := by
  have hn_min : n ≤ min m d := le_min hnm hnd
  let S_n : CompactSVD m d n :=
    ⟨leadingCols hn_min S.U, fun i ↦ S.s (Fin.castLE hn_min i), leadingCols hn_min S.V⟩
  have hrank_le : (A * B.pinv).rank ≤ n :=
    (Matrix.rank_mul_le_left A B.pinv).trans
      (A.rank_le_card_width.trans_eq (Fintype.card_fin n))
  have hs_tail : ∀ t : Fin (min m d), n ≤ t.1 → S.s t = 0 := fun t ht ↦ by
    have hnot : ¬ t.1 < (A * B.pinv).rank := Nat.not_lt.mpr (hrank_le.trans ht)
    have hnpos : ¬ 0 < S.s t := by rwa [hS.singularValues_pos_iff_lt_rank t]
    exact le_antisymm (not_lt.mp hnpos) (hS.1.2.2.1 t)
  have hSn_eval : A * B.pinv = S_n.eval := by
    rw [hS.1.2.2.2]
    ext a b
    rw [CompactSVD.eval_apply, CompactSVD.eval_apply]
    have hzero : ∀ t ∈ (Finset.univ : Finset (Fin (min m d))),
        t ∉ Finset.univ.filter (fun t : Fin (min m d) ↦ t.1 < n) →
        S.U a t * S.s t * S.V b t = 0 := fun t _ ht ↦ by
      have hge : n ≤ t.1 := by simpa using ht
      rw [hs_tail t hge, mul_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    symm
    refine Finset.sum_bij (fun i _ ↦ Fin.castLE hn_min i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ hij ↦ Fin.castLE_injective hn_min hij)
      (fun t ht ↦ ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)
    simp only [S_n, leadingCols_apply]
  have hSn_svd : S_n.IsCompactSVD (A * B.pinv) :=
    ⟨hS.1.1.leadingCols hn_min, hS.1.2.1.leadingCols hn_min,
      fun i ↦ hS.1.2.2.1 (Fin.castLE hn_min i), hSn_eval⟩
  have hs_eq : ({ U := D.U, s := fun i ↦ D.γ i / D.σ i, V := D.V } : CompactSVD m d n).s =
      S_n.s := by
    funext i
    change D.γ i / D.σ i = S.s (Fin.castLE hn_min i)
    have hcast : ((Fin.castLE hn_min i : Fin (min m d)) : ℕ) = (i : ℕ) := rfl
    rw [← h.singularValue_mul_pinv_right hB i, singularValue_def, ← hcast,
      ← hS.singularValues_eq (Fin.castLE hn_min i)]
  have hσ_pos : 0 < D.σ j := h.rank_right_eq_iff_forall_sigma_pos.mp hB j
  have hpos : 0 < D.γ j / D.σ j := div_pos hγ hσ_pos
  obtain ⟨ε, hε, hU, hV⟩ :=
    (h.isCompactSVD_mul_pinv_right hB).exists_sign_col_eq_of_simple_pos
      hSn_svd j hpos hs_eq hsimple
  refine ⟨ε, hε, ?_, ?_⟩
  · change (fun i ↦ S_n.U i j) = ε • (fun i ↦ D.U i j)
    exact hU
  · change (fun i ↦ S_n.V i j) = ε • (fun i ↦ D.V i j)
    exact hV

/-- **DEIM index coincidence with `A * B.pinv` for rectangular full-rank `B`**: when `B.rank = n`
and the first `k` generalized singular-value ratios `D.γ j / D.σ j` are positive and simple, the
DEIM row and column indices of any ordered thin SVD `S` of `A * B.pinv` coincide with
`(deimGCUR D hk A B).sA` and `(deimGCUR D hk A B).sB`, respectively. -/
theorem gcur_pp3_indices_eq_of_fullRank {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hnm : n ≤ m) (hnd : n ≤ d) (hB : B.rank = n) (hk : k ≤ n)
    {S : CompactSVD m d (min m d)} (hS : S.IsOrderedThinSVD (A * B.pinv))
    (hsimple : ∀ j : Fin k, 0 < D.γ (Fin.castLE hk j) ∧
      ∀ i : Fin n, i ≠ Fin.castLE hk j →
        D.γ i / D.σ i ≠ D.γ (Fin.castLE hk j) / D.σ (Fin.castLE hk j)) :
    deimDetIndices (leadingCols (hk.trans (le_min hnm hnd)) S.U) = (deimGCUR D hk A B).sA ∧
      deimDetIndices (leadingCols (hk.trans (le_min hnm hnd)) S.V) = (deimGCUR D hk A B).sB := by
  have hspec := fun j : Fin k ↦
    gcur_exists_sign_col_eq_of_orderedThinSVD_mul_pinv_right h hnm hnd hB hS (Fin.castLE hk j)
      (hsimple j).1 (hsimple j).2
  let ε : Fin k → ℝ := fun j ↦ (hspec j).choose
  have hε_ne : ∀ j : Fin k, ε j ≠ 0 := fun j ↦ by
    dsimp only [ε]
    rcases (hspec j).choose_spec.1 with h1 | h1 <;> [rw [h1]; rw [h1]] <;> norm_num
  have hSU : leadingCols (hk.trans (le_min hnm hnd)) S.U =
      leadingCols hk D.U * Matrix.diagonal ε := by
    ext i j
    have hj : S.U i (Fin.castLE (hk.trans (le_min hnm hnd)) j) =
        ε j * D.U i (Fin.castLE hk j) := congrFun (hspec j).choose_spec.2.1 i
    simp only [leadingCols_apply, Matrix.mul_diagonal]
    rw [mul_comm]
    exact hj
  have hSV : leadingCols (hk.trans (le_min hnm hnd)) S.V =
      leadingCols hk D.V * Matrix.diagonal ε := by
    ext i j
    have hj : S.V i (Fin.castLE (hk.trans (le_min hnm hnd)) j) =
        ε j * D.V i (Fin.castLE hk j) := congrFun (hspec j).choose_spec.2.2 i
    simp only [leadingCols_apply, Matrix.mul_diagonal]
    rw [mul_comm]
    exact hj
  have hU_li : LinearIndependent ℝ (leadingCols hk D.U).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective h.1.mulVec_injective hk
  have hV_li : LinearIndependent ℝ (leadingCols hk D.V).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective h.2.1.mulVec_injective hk
  rw [hSU, hSV, deimDetIndices_mul_diagonal hU_li hε_ne, deimDetIndices_mul_diagonal hV_li hε_ne,
    deimGCUR_sA, deimGCUR_sB]
  exact ⟨rfl, rfl⟩

/-- **DEIM index coincidence with `A * B⁻¹` for square nonsingular `B`**: when `d = n`, `IsUnit B`,
and the first `k` generalized singular-value ratios `D.γ j / D.σ j` are positive and simple, the
DEIM row and column indices of any ordered thin SVD `S` of `A * B⁻¹` coincide with
`(deimGCUR D hk A B).sA` and `(deimGCUR D hk A B).sB`, respectively. -/
theorem gcur_pp3_indices_eq_of_isUnit_sq {m n k : ℕ} [NeZero m] [NeZero n]
    {D : VanLoanGSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hnm : n ≤ m) (hB : IsUnit B) (hk : k ≤ n)
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD (A * B⁻¹))
    (hsimple : ∀ j : Fin k, 0 < D.γ (Fin.castLE hk j) ∧
      ∀ i : Fin n, i ≠ Fin.castLE hk j →
        D.γ i / D.σ i ≠ D.γ (Fin.castLE hk j) / D.σ (Fin.castLE hk j)) :
    deimDetIndices (leadingCols (hk.trans (le_min hnm le_rfl)) S.U) = (deimGCUR D hk A B).sA ∧
      deimDetIndices (leadingCols (hk.trans (le_min hnm le_rfl)) S.V) = (deimGCUR D hk A B).sB := by
  have hB_rank : B.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_isUnit hB),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hS' : S.IsOrderedThinSVD (A * B.pinv) := by rwa [Matrix.IsUnit.pinv_eq_inv hB]
  exact gcur_pp3_indices_eq_of_fullRank h hnm le_rfl hB_rank hk hS' hsimple

/-- **Column-index identity for `B = 1`**: when `d = n` and `B = 1`, `D.Y = D.V * D.sigmaMat⁻¹`
implies unconditionally that `(deimGCUR D hk A 1).p = deimDetIndices (leadingCols hk D.V)`. -/
theorem gcur_pp3_p_eq_of_one {m n k : ℕ} [NeZero m] [NeZero n]
    {D : VanLoanGSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsGSVD A (1 : Matrix (Fin n) (Fin n) ℝ)) (hk : k ≤ n) :
    (deimGCUR D hk A 1).p = deimDetIndices (leadingCols hk D.V) := by
  have hB_rank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    simpa only [Fintype.card_fin] using Matrix.rank_one (R := ℝ) (n := Fin n)
  have hσ_pos : ∀ i : Fin n, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB_rank
  have hσ_inv : D.sigmaMat⁻¹ = Matrix.diagonal fun i ↦ (D.σ i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [VanLoanGSVD.sigmaMat_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (hσ_pos i).ne'
  let d : Fin k → ℝ := fun j ↦ (D.σ (Fin.castLE hk j))⁻¹
  have hd_ne : ∀ j : Fin k, d j ≠ 0 := fun j ↦ inv_ne_zero (hσ_pos _).ne'
  have hY_eq : leadingCols hk D.Y = leadingCols hk D.V * Matrix.diagonal d := by
    ext i j
    have hij := congrFun (congrFun h.Y_eq_V_mul_sigmaMat_inv i) (Fin.castLE hk j)
    rw [hσ_inv, Matrix.mul_diagonal] at hij
    simpa only [leadingCols_apply, Matrix.mul_diagonal, d] using hij
  have hV_li : LinearIndependent ℝ (leadingCols hk D.V).col :=
    linearIndependent_col_leadingCols_of_mulVec_injective h.2.1.mulVec_injective hk
  rw [deimGCUR_p, hY_eq, deimDetIndices_mul_diagonal hV_li hd_ne]

/-- **Full equivalence with DEIM-CUR of `A` when `B = 1`**: when `d = n`, `B = 1`, and the first
`k` singular values of `A` are positive and simple, the indices, factors `C` and `R`, middle matrix
`M_A`, and approximation `approxA` of `deimGCUR D hk A 1` coincide with those of DEIM-CUR of `A`
computed from any ordered thin SVD `S` of `A`. -/
theorem gcur_pp3_eq_cur_of_one {m n k : ℕ} [NeZero m] [NeZero n]
    {D : VanLoanGSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsGSVD A (1 : Matrix (Fin n) (Fin n) ℝ)) (hnm : n ≤ m) (hk : k ≤ n)
    {S : CompactSVD m n (min m n)} (hS : S.IsOrderedThinSVD A)
    (hsimple : ∀ j : Fin k, 0 < A.singularValue j ∧
      ∀ i : Fin n, i ≠ Fin.castLE hk j →
        A.singularValue i ≠ A.singularValue (Fin.castLE hk j)) :
    let G := deimGCUR D hk A 1
    let s_cur := deimDetIndices (leadingCols (hk.trans (le_min hnm le_rfl)) S.U)
    let p_cur := deimDetIndices (leadingCols (hk.trans (le_min hnm le_rfl)) S.V)
    let C_cur := A * deimSelectionMatrix p_cur
    let R_cur := (deimSelectionMatrix s_cur)ᵀ * A
    G.sA = s_cur ∧ G.p = p_cur ∧ G.sB = p_cur ∧
      G.colA A = C_cur ∧ G.rowA A = R_cur ∧
      G.mA = curMiddleMatrix A C_cur R_cur ∧
      G.approxA A = C_cur * curMiddleMatrix A C_cur R_cur * R_cur := by
  intro G s_cur p_cur C_cur R_cur
  have hB_rank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    simpa only [Fintype.card_fin] using Matrix.rank_one (R := ℝ) (n := Fin n)
  have hσ_pos : ∀ i : Fin n, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB_rank
  have hsv : ∀ i : Fin n, A.singularValue i = D.γ i / D.σ i := fun i ↦ by
    have hsi := h.singularValue_mul_pinv_right hB_rank i
    rwa [pinv_one, Matrix.mul_one] at hsi
  have hsimple' : ∀ j : Fin k, 0 < D.γ (Fin.castLE hk j) ∧
      ∀ i : Fin n, i ≠ Fin.castLE hk j →
        D.γ i / D.σ i ≠ D.γ (Fin.castLE hk j) / D.σ (Fin.castLE hk j) := by
    intro j
    obtain ⟨hj_pos, hj_ne⟩ := hsimple j
    have hcast_eq : (j : ℕ) = (Fin.castLE hk j : ℕ) := rfl
    have hj_pos' : 0 < D.γ (Fin.castLE hk j) / D.σ (Fin.castLE hk j) := by
      rwa [← hsv (Fin.castLE hk j), ← hcast_eq]
    have hγ_pos : 0 < D.γ (Fin.castLE hk j) :=
      (div_pos_iff_of_pos_right (hσ_pos (Fin.castLE hk j))).mp hj_pos'
    refine ⟨hγ_pos, fun i hi ↦ ?_⟩
    rw [← hsv i, ← hsv (Fin.castLE hk j), ← hcast_eq]
    exact hj_ne i hi
  have hS' : S.IsOrderedThinSVD (A * (1 : Matrix (Fin n) (Fin n) ℝ).pinv) := by
    rwa [pinv_one, Matrix.mul_one]
  obtain ⟨hsA_eq, hsB_eq⟩ := gcur_pp3_indices_eq_of_fullRank h hnm le_rfl hB_rank hk hS' hsimple'
  have hp_eq : G.p = p_cur := by
    calc G.p = deimDetIndices (leadingCols hk D.V) := gcur_pp3_p_eq_of_one h hk
      _ = G.sB := (deimGCUR_sB D hk A 1).symm
      _ = p_cur := hsB_eq.symm
  have hcol_eq : G.colA A = C_cur := by
    rw [GeneralizedCUR.colA_def, GeneralizedCUR.selP_def, hp_eq]
  have hrow_eq : G.rowA A = R_cur := by
    rw [GeneralizedCUR.rowA_def, GeneralizedCUR.selSA_def, ← hsA_eq]
  have hmA_eq : G.mA = curMiddleMatrix A C_cur R_cur := by
    have hmA_raw : G.mA = curMiddleMatrix A (G.colA A) (G.rowA A) := by
      rw [deimGCUR_mA, GeneralizedCUR.colA_def, GeneralizedCUR.rowA_def,
        GeneralizedCUR.selP_def, GeneralizedCUR.selSA_def, deimGCUR_p, deimGCUR_sA]
    rw [hmA_raw, hcol_eq, hrow_eq]
  refine ⟨hsA_eq.symm, hp_eq, hsB_eq.symm, hcol_eq, hrow_eq, hmA_eq, ?_⟩
  rw [GeneralizedCUR.approxA_def, hcol_eq, hrow_eq, hmA_eq]

/-- **Induced compact SVD correspondence for full-rank `B`**: the GSVD-induced compact SVD
`S_ind := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩` of `A * B.pinv` has nonincreasing singular values and
induces `(deimGCUR D hk A B).sA` and `(deimGCUR D hk A B).sB` unconditionally whenever
`B.rank = n`. -/
theorem gcur_pp3_induced_svd_fullRank {m d n k : ℕ} [NeZero m] [NeZero d] [NeZero n]
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (hk : k ≤ n) :
    let S_ind : CompactSVD m d n := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩
    S_ind.IsCompactSVD (A * B.pinv) ∧ Antitone S_ind.s ∧
      deimDetIndices (leadingCols hk S_ind.U) = (deimGCUR D hk A B).sA ∧
      deimDetIndices (leadingCols hk S_ind.V) = (deimGCUR D hk A B).sB := by
  intro S_ind
  have hσ_pos : ∀ i : Fin n, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hanti : Antitone S_ind.s := fun a b hab ↦
    div_le_div₀ (h.2.2.2.1 a).1 (h.2.2.2.2.2.2.1 hab) (hσ_pos a) (h.2.2.2.2.2.2.2.1 hab)
  exact ⟨h.isCompactSVD_mul_pinv_right hB, hanti, (deimGCUR_sA D hk A B).symm,
    (deimGCUR_sB D hk A B).symm⟩

/-- **Induced compact SVD correspondence for square nonsingular `B`**: when `d = n` and `IsUnit B`,
the GSVD-induced compact SVD `S_ind := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩` of `A * B⁻¹` has
nonincreasing singular values and induces `(deimGCUR D hk A B).sA` and `.sB` unconditionally. -/
theorem gcur_pp3_induced_svd_isUnit_sq {m n k : ℕ} [NeZero m] [NeZero n]
    {D : VanLoanGSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : IsUnit B) (hk : k ≤ n) :
    let S_ind : CompactSVD m n n := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩
    S_ind.IsCompactSVD (A * B⁻¹) ∧ Antitone S_ind.s ∧
      deimDetIndices (leadingCols hk S_ind.U) = (deimGCUR D hk A B).sA ∧
      deimDetIndices (leadingCols hk S_ind.V) = (deimGCUR D hk A B).sB := by
  have hB_rank : B.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_isUnit hB),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  simpa only [Matrix.IsUnit.pinv_eq_inv hB] using gcur_pp3_induced_svd_fullRank h hB_rank hk

/-- **Induced compact SVD correspondence for `B = 1`**: when `d = n` and `B = 1`,
`deimGCUR D hk A 1` coincides unconditionally in all indices, `colA`, `rowA`, `mA`, and `approxA`
with the DEIM-CUR decomposition built from the GSVD-induced compact SVD
`S_ind := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩` of `A`. -/
theorem gcur_pp3_induced_svd_eq_cur_of_one {m n k : ℕ} [NeZero m] [NeZero n]
    {D : VanLoanGSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsGSVD A (1 : Matrix (Fin n) (Fin n) ℝ)) (hk : k ≤ n) :
    let S_ind : CompactSVD m n n := ⟨D.U, fun i ↦ D.γ i / D.σ i, D.V⟩
    let G := deimGCUR D hk A 1
    let s_cur := deimDetIndices (leadingCols hk S_ind.U)
    let p_cur := deimDetIndices (leadingCols hk S_ind.V)
    let C_cur := A * deimSelectionMatrix p_cur
    let R_cur := (deimSelectionMatrix s_cur)ᵀ * A
    S_ind.IsCompactSVD A ∧ Antitone S_ind.s ∧
      G.sA = s_cur ∧ G.p = p_cur ∧ G.sB = p_cur ∧
      G.colA A = C_cur ∧ G.rowA A = R_cur ∧
      G.mA = curMiddleMatrix A C_cur R_cur ∧
      G.approxA A = C_cur * curMiddleMatrix A C_cur R_cur * R_cur := by
  intro S_ind G s_cur p_cur C_cur R_cur
  obtain ⟨hsvd, hanti, hsA, hsB⟩ := gcur_pp3_induced_svd_isUnit_sq h isUnit_one hk
  rw [inv_one, Matrix.mul_one] at hsvd
  have hp : G.p = p_cur := gcur_pp3_p_eq_of_one h hk
  have hcol : G.colA A = C_cur := by rw [GeneralizedCUR.colA_def, GeneralizedCUR.selP_def, hp]
  have hrow : G.rowA A = R_cur := by
    rw [GeneralizedCUR.rowA_def, GeneralizedCUR.selSA_def, hsA.symm]
  have hmA : G.mA = curMiddleMatrix A C_cur R_cur := by
    have hmA_raw : G.mA = curMiddleMatrix A (G.colA A) (G.rowA A) := by
      rw [deimGCUR_mA, GeneralizedCUR.colA_def, GeneralizedCUR.rowA_def,
        GeneralizedCUR.selP_def, GeneralizedCUR.selSA_def, deimGCUR_p, deimGCUR_sA]
    rw [hmA_raw, hcol, hrow]
  refine ⟨hsvd, hanti, hsA.symm, hp, hsB.symm, hcol, hrow, hmA, ?_⟩
  rw [GeneralizedCUR.approxA_def, hcol, hrow, hmA]

end PropositionFive

end Papers.arxiv_2107_03126
