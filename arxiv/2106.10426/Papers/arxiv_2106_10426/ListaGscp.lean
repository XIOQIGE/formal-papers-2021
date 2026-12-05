module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.ListaGscpParams

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Convergence Rate of LISTA-GSCP (Theorem 2)

Formalizes Section IV-B–C and Appendix B of Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`):
the no-false-positive property (Lemma 1), one-sample active-row and mixed `\ell_{2,1}` recursive
bounds (`\eqref{mid1}`–`\eqref{mid2}`), dataset-wide geometric error bounds, linear convergence
of LISTA-GSCP (Theorem 2, `thm:convergence1`), its noiseless reduction, a joint intended-domain
non-vacuity witness on `overcompleteNormalizedDict`, and a counterexample/repair for Erratum 3 in
`\eqref{mid2}` and Section IV-C.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.lemma1_no_false_positives`,
  `Papers.arxiv_2106_10426.listaGSCPIter_row_eq_zero_of_notMem_nonzeroRowFinset`,
  `Papers.arxiv_2106_10426.lemma1_no_false_positives_col`.
- `Papers.arxiv_2106_10426.rowL2Norm_sub_listaGSCPIter_succ_le`,
  `Papers.arxiv_2106_10426.rowL2L1Norm_listaGSCPIter_succ_le`,
  `Papers.arxiv_2106_10426.rowL2L1Norm_listaGSCPIter_succ_le_col`.
- `Papers.arxiv_2106_10426.listaGscpRateConst`,
  `Papers.arxiv_2106_10426.listaGscpNoiseConst`,
  `Papers.arxiv_2106_10426.listaGscpColNoiseConst`.
- `Papers.arxiv_2106_10426.supListaGscpL21Err_le_geom`,
  `Papers.arxiv_2106_10426.supListaGscpL21Err_le_geom_col`,
  `Papers.arxiv_2106_10426.thm_convergence1`,
  `Papers.arxiv_2106_10426.thm_convergence1_col`,
  `Papers.arxiv_2106_10426.exists_listaGscp_convergence`,
  `Papers.arxiv_2106_10426.thm_convergence1_noiseless`,
  `Papers.arxiv_2106_10426.thm_convergence1_nonvacuous`,
  `Papers.arxiv_2106_10426.erratum3_mid2_and_noise_const_counterexample`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Theorem 2 (`\label{thm:convergence1}`, lines 664–677): `thm_convergence1`,
  `thm_convergence1_col`, `exists_listaGscp_convergence`, `thm_convergence1_noiseless`.
- Lemma 1 (`\label{le:nofp}`, lines 767–780, Appendix B lines 1372–1417):
  `lemma1_no_false_positives`, `listaGSCPIter_row_eq_zero_of_notMem_nonzeroRowFinset`,
  `lemma1_no_false_positives_col`.
- Section IV-B–C, Eqs. `\eqref{mid1}`–`\eqref{mid2}` and lines 783–878:
  `rowL2Norm_sub_listaGSCPIter_succ_le`, `rowL2L1Norm_listaGSCPIter_succ_le`,
  `rowL2L1Norm_listaGSCPIter_succ_le_col`, `supListaGscpL21Err_succ_le`,
  `supListaGscpL21Err_le_geom`, `supListaGscpL21Err_le_geom_col`.

## Formalization Notes

**Erratum 3** (`LISTA.tex` Section IV-B `\eqref{mid2}` line 834 and Section IV-C lines 846–847,
860, 863, 865): using the paper's row-wise definition `C_W = max_k ‖W^k‖_{2,1}` (line 836), the
column-norm sum `\sum_{i ∈ I} ‖W^k[:,i]‖_2` in `\eqref{mid1}` (line 819) cannot be bounded by
`‖W^k‖_{2,1}` alone when `|I| ≥ 2` / `s ≥ 2`, refuting the `+ σ C_W` term in lines 834 and
846–847 and the `(s + 1) C_W` numerator in lines 860, 863, and 865
(`erratum3_mid2_and_noise_const_counterexample`). The sharp row-norm repair replaces `+ σ C_W` by
`+ |I| σ C_W` (`rowL2L1Norm_listaGSCPIter_succ_le`), `+ s σ C_W` (`supListaGscpL21Err_succ_le`),
and `(s + 1)` by `2 s` (`listaGscpNoiseConst`, `thm_convergence1`), while the `*_col` variants
preserve `(s + 1)` under the column-norm definition `weightSeqColL21Sup W = sup_k ‖(W^k)ᵀ‖_{2,1}`.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section NoFalsePositivesAndSampleBounds

private lemma colEuclidean_eq_toLp_col {p q : Type*} (W : Matrix p q ℝ) (i : q) :
    Matrix.colEuclidean W i = WithLp.toLp 2 (W.col i) := by
  ext c; simp [Matrix.colEuclidean_apply, Matrix.col_apply]

private lemma norm_rowVec_transpose_mul_le {p q r : Type*} [Fintype p] [Fintype r]
    (W : Matrix p q ℝ) (Z : Matrix p r ℝ) (i : q) :
    ‖(Wᵀ * Z).rowVec i‖ ≤ ‖Matrix.colEuclidean W i‖ * ‖Z‖ := by
  have h : (Wᵀ * Z).rowVec i = WithLp.toLp 2 (Zᵀ *ᵥ W.col i) := by
    ext c
    simp [PaperLib.Matrix.rowVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h, colEuclidean_eq_toLp_col]
  exact norm_transpose_mulVec_le (W.col i) Z

private lemma nonzeroRowFinset_sub_subset {q r : Type*} [Fintype q] {A B : Matrix q r ℝ}
    (h : A.nonzeroRowFinset ⊆ B.nonzeroRowFinset) :
    (A - B).nonzeroRowFinset ⊆ B.nonzeroRowFinset := by
  intro i hi
  rw [Matrix.mem_nonzeroRowFinset_iff] at hi
  by_contra hiB
  obtain ⟨j, hj⟩ := hi
  have hjA : A i j = 0 := by
    by_contra hAne
    exact hiB (h ((Matrix.mem_nonzeroRowFinset_iff A i).mpr ⟨j, hAne⟩))
  have hjB : B i j = 0 := by
    by_contra hBne
    exact hiB ((Matrix.mem_nonzeroRowFinset_iff B i).mpr ⟨j, hBne⟩)
  exact hj (by simp [hjA, hjB])

private lemma preMsto_rowVec_eq {p q r : Type*} [Fintype p] [Fintype q]
    {S : Matrix p q ℝ} (Wk : Matrix p q ℝ) {Xnat : Matrix q r ℝ} (Xk : Matrix q r ℝ)
    {Z : Matrix p r ℝ} (hsupp : Xk.nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset) (i : q) :
    (Xk + Wkᵀ * (S * Xnat + Z - S * Xk)).rowVec i =
      Xk.rowVec i -
        (∑ j ∈ Xnat.nonzeroRowFinset, (Wkᵀ * S) i j • (Xk - Xnat).rowVec j) +
        (Wkᵀ * Z).rowVec i := by
  have hmat : Xk + Wkᵀ * (S * Xnat + Z - S * Xk) = Xk - (Wkᵀ * S) * (Xk - Xnat) + Wkᵀ * Z := by
    rw [show S * Xnat + Z - S * Xk = Z - S * (Xk - Xnat) by rw [Matrix.mul_sub]; abel,
      Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hmat, rowVec_add, rowVec_sub]; congr 2; ext c
  rw [PaperLib.Matrix.rowVec_apply, Matrix.mul_apply, show
    (∑ j ∈ Xnat.nonzeroRowFinset, (Wkᵀ * S) i j • (Xk - Xnat).rowVec j) c =
      ∑ j ∈ Xnat.nonzeroRowFinset, (Wkᵀ * S) i j * (Xk - Xnat) j c by simp]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  have hj0 : (Xk - Xnat) j = 0 := by
    by_contra hne
    exact hj (nonzeroRowFinset_sub_subset hsupp
      ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero _ j).mpr hne))
  have hjc := congrFun hj0 c
  simp only [Matrix.sub_apply, Pi.zero_apply] at hjc
  simp [hjc]

private lemma norm_sum_offDiag_le {p q r : Type*} [Fintype p] [Finite q] [Fintype r]
    {Wk S : Matrix p q ℝ} (hWk : Wk ∈ goodWeightSet S) {I : Finset q} {i : q} (hi : i ∉ I)
    (D : Matrix q r ℝ) :
    ‖∑ j ∈ I, (Wkᵀ * S) i j • D.rowVec j‖ ≤
      S.generalizedMutualCoherence * ∑ j ∈ I, D.rowL2Norm j := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [norm_smul, Real.norm_eq_abs, ← rowL2Norm_eq_norm_rowVec,
    transpose_mul_apply_eq_inner_colEuclidean]
  exact mul_le_mul_of_nonneg_right
    (abs_inner_colEuclidean_le_of_mem_goodWeightSet hWk fun h ↦ hi (h ▸ hj))
    (Matrix.rowL2Norm_nonneg D j)

private lemma sum_sum_erase_eq {q : Type*} [DecidableEq q] (I : Finset q) (f : q → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, f j) = ((I.card : ℝ) - 1) * ∑ j ∈ I, f j := by
  rw [Finset.sum_congr rfl fun i hi ↦ eq_sub_of_add_eq (Finset.sum_erase_add I f hi),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
variable {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ} {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}
variable {Xnat : Matrix q r ℝ} {Z : Matrix p r ℝ}

private lemma theta_nonneg_of_eq {CW : ℝ} (hσ : 0 ≤ σ) (hCW : 0 ≤ CW) {k : ℕ}
    (hth : theta k = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W theta β s σ k + σ * CW) :
    0 ≤ theta k :=
  hth ▸ add_nonneg (mul_nonneg (Matrix.generalizedMutualCoherence_nonneg S)
    (supListaGscpL21Err_nonneg S W theta β s σ k)) (mul_nonneg hσ hCW)

private lemma colNorm_le_weightSeqL21Sup (hW : ∀ k, W k ∈ goodWeightSet S) (k : ℕ) (i : q) :
    ‖Matrix.colEuclidean (W k) i‖ ≤ weightSeqL21Sup W :=
  (colL2Norm_eq_norm_colEuclidean (W k) i ▸ colL2Norm_le_rowL2L1Norm (W k) i).trans
    (rowL2L1Norm_le_weightSeqL21Sup hW k)

private lemma sum_colNorm_le_weightSeqColL21Sup (hW : ∀ k, W k ∈ goodWeightSet S) (I : Finset q)
    (k : ℕ) : ∑ i ∈ I, ‖Matrix.colEuclidean (W k) i‖ ≤ weightSeqColL21Sup W :=
  ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans_eq
    (colL2L1Norm_eq_sum_colEuclidean (W k)).symm).trans
    (colL2L1Norm_le_weightSeqColL21Sup hW k)

private lemma no_false_positives_of_colBound {CW : ℝ} (hβ : 0 ≤ β) (hCW0 : 0 ≤ CW)
    (hW : ∀ k, W k ∈ goodWeightSet S) (hcol : ∀ k i, ‖Matrix.colEuclidean (W k) i‖ ≤ CW)
    (htheta : ∀ k, theta k = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W theta β s σ k + σ * CW)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset := by
  have hZ : ‖Z‖ ≤ σ := ((mem_signalNoiseClass_iff (X := Xnat) (Z := Z)).mp hmem).2.2
  have hμ0 : 0 ≤ S.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg S
  induction k with
  | zero => simp [listaGSCPIter_zero, Matrix.nonzeroRowFinset_zero]
  | succ k ih =>
    intro i hi; by_contra hnot
    set Xk := listaGSCPIter S W theta (S * Xnat + Z) 0 k
    set Q := Xk + (W k)ᵀ * (S * Xnat + Z - S * Xk)
    have hXk_i : Xk i = 0 := by_contra fun hne ↦
      hnot (ih ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero Xk i).mpr hne))
    have hXk0 : Xk.rowVec i = 0 := (rowVec_eq_zero_iff Xk i).mpr hXk_i
    have hQle : Q.rowL2Norm i ≤ theta k := by
      rw [rowL2Norm_eq_norm_rowVec, preMsto_rowVec_eq (W k) Xk ih i, hXk0, zero_sub, htheta k]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; refine (norm_sum_offDiag_le (hW k) hnot (Xk - Xnat)).trans ?_
        rw [← rowL2L1Norm_eq_sum_support (nonzeroRowFinset_sub_subset ih)]
        exact mul_le_mul_of_nonneg_left
          (rowL2L1Norm_le_supListaGscpL21Err S W theta hβ k hmem) hμ0
      · exact (norm_rowVec_transpose_mul_le (W k) Z i).trans
          ((mul_le_mul (hcol k i) hZ (norm_nonneg Z) hCW0).trans_eq (mul_comm CW σ))
    exact ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero _ i).mp hi)
      (by rw [listaGSCPIter_succ]; exact msto_row_eq_zero_of_le Q hQle)

/-- Lemma 1 (`le:nofp`, Appendix B): `(X^k).nonzeroRowFinset ⊆ X^♮.nonzeroRowFinset` under
`ListaGscpGoodParameters`. -/
theorem lemma1_no_false_positives (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset :=
  no_false_positives_of_colBound hβ (weightSeqL21Sup_nonneg W) hgood.goodWeight
    (colNorm_le_weightSeqL21Sup hgood.goodWeight) hgood.theta_eq hmem k

/-- Inactive-row zero corollary `\eqref{eq:nofalsepositive1}` of `lemma1_no_false_positives`. -/
theorem listaGSCPIter_row_eq_zero_of_notMem_nonzeroRowFinset (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ)
    {i : q} (hi : i ∉ Xnat.nonzeroRowFinset) :
    listaGSCPIter S W theta (S * Xnat + Z) 0 k i = 0 := by
  by_contra hne
  exact hi (lemma1_no_false_positives hβ hgood hmem k
    ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero _ i).mpr hne))

/-- Column-norm variant of Lemma 1 (`le:nofp`) under `ListaGscpGoodParametersCol`. -/
theorem lemma1_no_false_positives_col (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParametersCol (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset :=
  no_false_positives_of_colBound hβ (weightSeqColL21Sup_nonneg W) hgood.goodWeight
    (fun j i ↦ by simpa using sum_colNorm_le_weightSeqColL21Sup hgood.goodWeight {i} j)
    hgood.theta_eq hmem k

private lemma active_row_bound_of_supp [DecidableEq q] {k : ℕ} (hWk : W k ∈ goodWeightSet S)
    (hθk : 0 ≤ theta k)
    (hsupp : (listaGSCPIter S W theta (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆
      Xnat.nonzeroRowFinset)
    {i : q} (hi : i ∈ Xnat.nonzeroRowFinset) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2Norm i ≤
      S.generalizedMutualCoherence * ∑ j ∈ Xnat.nonzeroRowFinset.erase i,
        (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2Norm j +
        theta k + ‖Matrix.colEuclidean (W k) i‖ * ‖Z‖ := by
  set Xk := listaGSCPIter S W theta (S * Xnat + Z) 0 k
  set Q := Xk + (W k)ᵀ * (S * Xnat + Z - S * Xk)
  obtain ⟨g, hg_norm, -, hg_eq⟩ := msto_row_subdifferential_spec hθk Q i
  have hvec : (msto (theta k) Q - Xnat).rowVec i =
      (-(∑ j ∈ Xnat.nonzeroRowFinset.erase i, ((W k)ᵀ * S) i j • (Xk - Xnat).rowVec j) -
        theta k • g) + ((W k)ᵀ * Z).rowVec i := by
    rw [rowVec_sub, hg_eq, preMsto_rowVec_eq (W k) Xk hsupp i, ← Finset.add_sum_erase _ _ hi,
      diag_transpose_mul_of_mem_goodWeightSet hWk i, one_smul, rowVec_sub]; abel
  rw [listaGSCPIter_succ, rowL2Norm_eq_norm_rowVec, hvec]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    (norm_rowVec_transpose_mul_le (W k) Z i))
  · rw [norm_neg]; exact norm_sum_offDiag_le hWk (Finset.notMem_erase i _) (Xk - Xnat)
  · rw [norm_smul, Real.norm_of_nonneg hθk]; exact mul_le_of_le_one_right hθk hg_norm

/-- Active-row error bound `\eqref{mid1}` (`LISTA.tex` lines 814–820) for
`i ∈ Xnat.nonzeroRowFinset`. -/
theorem rowL2Norm_sub_listaGSCPIter_succ_le [DecidableEq q] (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) {i : q} (hi : i ∈ Xnat.nonzeroRowFinset) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2Norm i ≤
      S.generalizedMutualCoherence * ∑ j ∈ Xnat.nonzeroRowFinset.erase i,
        (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2Norm j +
        theta k + ‖Matrix.colEuclidean (W k) i‖ * ‖Z‖ :=
  active_row_bound_of_supp (hgood.goodWeight k)
    (theta_nonneg_of_eq ((norm_nonneg Z).trans ((mem_signalNoiseClass_iff).mp hmem).2.2)
      (weightSeqL21Sup_nonneg W) (hgood.theta_eq k))
    (lemma1_no_false_positives hβ hgood hmem k) hi

private lemma rowL2L1Norm_succ_le_aux {B : ℝ} {k : ℕ} (hWk : W k ∈ goodWeightSet S)
    (hθk : 0 ≤ theta k)
    (hsupp_k : (listaGSCPIter S W theta (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆
      Xnat.nonzeroRowFinset)
    (hsupp_k1 : (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1)).nonzeroRowFinset ⊆
      Xnat.nonzeroRowFinset)
    (hnoise : ∑ i ∈ Xnat.nonzeroRowFinset, ‖Matrix.colEuclidean (W k) i‖ * ‖Z‖ ≤ B) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2L1Norm ≤
      S.generalizedMutualCoherence * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) *
        (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2L1Norm +
        (Xnat.nonzeroRowFinset.card : ℝ) * theta k + B := by
  classical
  rw [rowL2L1Norm_eq_sum_support (nonzeroRowFinset_sub_subset hsupp_k1),
    rowL2L1Norm_eq_sum_support (nonzeroRowFinset_sub_subset hsupp_k)]
  refine (Finset.sum_le_sum fun i hi ↦ active_row_bound_of_supp hWk hθk hsupp_k hi).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_erase_eq,
    Finset.sum_const, nsmul_eq_mul]; linarith

/-- Column-norm variant of `\eqref{mid2}` under `ListaGscpGoodParametersCol`
(`weightSeqColL21Sup W`), matching `\sum_{i ∈ I} ‖W^k[:,i]‖_2` on `LISTA.tex:833` (Erratum 3). -/
theorem rowL2L1Norm_listaGSCPIter_succ_le_col (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParametersCol (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2L1Norm ≤
      S.generalizedMutualCoherence * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) *
        (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2L1Norm +
        (Xnat.nonzeroRowFinset.card : ℝ) * theta k + σ * weightSeqColL21Sup W := by
  have hZ : ‖Z‖ ≤ σ := ((mem_signalNoiseClass_iff (X := Xnat) (Z := Z)).mp hmem).2.2
  refine rowL2L1Norm_succ_le_aux (hgood.goodWeight k)
    (theta_nonneg_of_eq ((norm_nonneg Z).trans hZ) (weightSeqColL21Sup_nonneg W)
      (hgood.theta_eq k))
    (lemma1_no_false_positives_col hβ hgood hmem k)
    (lemma1_no_false_positives_col hβ hgood hmem (k + 1)) ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul (sum_colNorm_le_weightSeqColL21Sup hgood.goodWeight _ k) hZ (norm_nonneg Z)
    (weightSeqColL21Sup_nonneg W)).trans_eq (mul_comm _ σ)

/-- Repaired one-sample mixed `\ell_{2,1}` recursive bound `\eqref{mid2}` (`LISTA.tex:834`,
Erratum 3) under `ListaGscpGoodParameters`: carries factor `Xnat.nonzeroRowFinset.card` on
`σ * C_W`. -/
theorem rowL2L1Norm_listaGSCPIter_succ_le (hβ : 0 ≤ β)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta)
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s σ) (k : ℕ) :
    (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2L1Norm ≤
      S.generalizedMutualCoherence * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) *
        (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2L1Norm +
        (Xnat.nonzeroRowFinset.card : ℝ) * theta k +
        (Xnat.nonzeroRowFinset.card : ℝ) * σ * weightSeqL21Sup W := by
  have hZ : ‖Z‖ ≤ σ := ((mem_signalNoiseClass_iff (X := Xnat) (Z := Z)).mp hmem).2.2
  refine rowL2L1Norm_succ_le_aux (hgood.goodWeight k)
    (theta_nonneg_of_eq ((norm_nonneg Z).trans hZ) (weightSeqL21Sup_nonneg W) (hgood.theta_eq k))
    (lemma1_no_false_positives hβ hgood hmem k) (lemma1_no_false_positives hβ hgood hmem (k + 1)) ?_
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul (colNorm_le_weightSeqL21Sup hgood.goodWeight k i)
    hZ (norm_nonneg Z) (weightSeqL21Sup_nonneg W)).trans_eq (by simp [nsmul_eq_mul]; ring)

end NoFalsePositivesAndSampleBounds

section WholeDatasetAndTheorem2

/-- Exponential convergence rate constant `c = -log(2 * μ̃ * s - μ̃)` (`LISTA.tex` line 863). -/
noncomputable def listaGscpRateConst {p q : Type*} [Fintype p] (S : Matrix p q ℝ) (s : ℕ) : ℝ :=
  -Real.log (2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence)

/-- Repaired noise amplification constant `C` depending only on `(S, s)` under
`ListaGscpGoodParameters` (`2 * s` numerator repairing `(s + 1)` on `LISTA.tex:863`, Erratum 3). -/
noncomputable def listaGscpNoiseConst {p q : Type*} [Fintype p] [Fintype q]
    (S : Matrix p q ℝ) (s : ℕ) : ℝ :=
  (2 * (s : ℝ) * ((Fintype.card p : ℝ) * Real.sqrt (Fintype.card q) * minGoodWeightMaxNorm S)) /
    (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (s : ℝ))

/-- Column-norm noise constant `C` depending only on `(S, s)` under `ListaGscpGoodParametersCol`,
preserving the `(s + 1)` factor of `LISTA.tex:863` via `weightSeqColL21Sup`. -/
noncomputable def listaGscpColNoiseConst {p q : Type*} [Fintype p] [Fintype q]
    (S : Matrix p q ℝ) (s : ℕ) : ℝ :=
  (((s : ℝ) + 1) * ((Fintype.card q : ℝ) * Real.sqrt (Fintype.card p) * minGoodWeightMaxNorm S)) /
    (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (s : ℝ))

private lemma card_sub_one_mul_le {μ A E : ℝ} {c s : ℕ}
    (hμ : 0 ≤ μ) (hA0 : 0 ≤ A) (hAE : A ≤ E) (hc : c ≤ s) (hs : 1 ≤ s) :
    μ * ((c : ℝ) - 1) * A ≤ μ * ((s : ℝ) - 1) * E := by
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hs)
  rcases Nat.eq_zero_or_pos c with rfl | _
  · simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one, neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg hμ hA0)).trans
      (mul_nonneg (mul_nonneg hμ hs1) (hA0.trans hAE))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr hc) 1) hμ)
      hAE hA0 (mul_nonneg hμ hs1)

private lemma rate_bounds_of_sparsity {μ : ℝ} {s : ℕ}
    (hs_pos : 1 ≤ s) (hμ_pos : 0 < μ) (hs_upper : (s : ℝ) < (1 + 1 / μ) / 2) :
    0 < 2 * μ * (s : ℝ) - μ ∧ 2 * μ * (s : ℝ) - μ < 1 ∧ 0 < 1 + μ - 2 * μ * (s : ℝ) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs_pos
  have hmul := mul_lt_mul_of_pos_left hs_upper (by positivity : 0 < 2 * μ)
  have hsimp : 2 * μ * ((1 + 1 / μ) / 2) = μ + 1 := by field_simp [hμ_pos.ne']
  exact ⟨by nlinarith, by linarith, by linarith⟩

private lemma linear_rec_geom_le {E : ℕ → ℝ} {ρ E0 d : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hd0 : 0 ≤ d) (h0 : E 0 ≤ E0) (hstep : ∀ k, E (k + 1) ≤ ρ * E k + d) (k : ℕ) :
    E k ≤ ρ ^ k * E0 + d / (1 - ρ) := by
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction k with
  | zero => simpa using le_add_of_le_of_nonneg h0 (div_nonneg hd0 hden.le)
  | succ k ih =>
    exact (hstep k).trans ((by gcongr : ρ * E k + d ≤ ρ * (ρ ^ k * E0 + d / (1 - ρ)) + d).trans_eq
      (by rw [pow_succ']; field_simp [hden.ne']; ring))

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
variable {S : Matrix p q ℝ} {β : ℝ} {s : ℕ} {σ : ℝ} {W : ℕ → Matrix p q ℝ} {theta : ℕ → ℝ}

private noncomputable abbrev cohRho (S : Matrix p q ℝ) (s : ℕ) : ℝ :=
  2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence

private noncomputable abbrev cohDen (S : Matrix p q ℝ) (s : ℕ) : ℝ :=
  1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (s : ℝ)

private lemma supListaGscpL21Err_succ_le_aux {CW a : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hCW0 : 0 ≤ CW)
    (hs_pos : 1 ≤ s) (hth : ∀ j, theta j = S.generalizedMutualCoherence *
      supListaGscpL21Err (r := r) S W theta β s σ j + σ * CW)
    (hsample : ∀ k (Xnat : Matrix q r ℝ) (Z : Matrix p r ℝ), (Xnat, Z) ∈ signalNoiseClass β s σ →
      (listaGSCPIter S W theta (S * Xnat + Z) 0 (k + 1) - Xnat).rowL2L1Norm ≤
        S.generalizedMutualCoherence * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) *
          (listaGSCPIter S W theta (S * Xnat + Z) 0 k - Xnat).rowL2L1Norm +
          (Xnat.nonzeroRowFinset.card : ℝ) * theta k + a * σ * CW) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ (k + 1) ≤
      cohRho S s * supListaGscpL21Err (r := r) S W theta β s σ k + ((s : ℝ) + a) * σ * CW := by
  have hμ0 : 0 ≤ S.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg S
  have hθk := theta_nonneg_of_eq hσ hCW0 (hth k)
  rw [supListaGscpL21Err_le_iff (r := r) S W theta hβ hσ s (k + 1)]
  rintro ⟨Xnat, Z⟩ hmem
  have hcs : Xnat.nonzeroRowFinset.card ≤ s := ((mem_signalNoiseClass_iff).mp hmem).2.1
  have h2 := card_sub_one_mul_le hμ0 (Matrix.rowL2L1Norm_nonneg _)
    (rowL2L1Norm_le_supListaGscpL21Err (r := r) S W theta hβ k (pair := (Xnat, Z)) hmem) hcs hs_pos
  exact ((hsample k Xnat Z hmem).trans
    (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcs) hθk))
      le_rfl)).trans_eq (by rw [hth k, cohRho]; ring)

/-- Repaired dataset one-step bound (`LISTA.tex:846–847`, Erratum 3) under
`ListaGscpGoodParameters`: carries `2 * s * σ * weightSeqL21Sup W` in place of `+ σ * C_W`. -/
theorem supListaGscpL21Err_succ_le (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ (k + 1) ≤
      (2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence) *
        supListaGscpL21Err (r := r) S W theta β s σ k + 2 * (s : ℝ) * σ * weightSeqL21Sup W := by
  refine (supListaGscpL21Err_succ_le_aux (a := (s : ℝ)) hβ hσ (weightSeqL21Sup_nonneg W) hs_pos
    hgood.theta_eq (fun j Xnat Z hmem ↦ ?_) k).trans_eq (by rw [cohRho]; ring)
  have hcsR : (Xnat.nonzeroRowFinset.card : ℝ) ≤ (s : ℝ) :=
    Nat.cast_le.mpr ((mem_signalNoiseClass_iff).mp hmem).2.1
  have hCW0 := weightSeqL21Sup_nonneg W
  refine (rowL2L1Norm_listaGSCPIter_succ_le hβ hgood hmem j).trans ?_
  gcongr

private lemma supListaGscpL21Err_le_geom_aux {CW m : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hCW0 : 0 ≤ CW)
    (hm0 : 0 ≤ m) (hs_pos : 1 ≤ s) (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hstep : ∀ j, supListaGscpL21Err (r := r) S W theta β s σ (j + 1) ≤
      cohRho S s * supListaGscpL21Err (r := r) S W theta β s σ j + m * σ * CW) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ k ≤
      cohRho S s ^ k * ((s : ℝ) * β) + ((m * CW) / cohDen S s) * σ := by
  obtain ⟨hρ0, hρ1, _⟩ := rate_bounds_of_sparsity hs_pos hμ_pos hs_upper
  refine (linear_rec_geom_le hρ0.le hρ1 (by positivity)
    (supListaGscpL21Err_zero_le (r := r) S W theta hβ hσ s) hstep k).trans_eq ?_
  congr 1; rw [show 1 - cohRho S s = cohDen S s by rw [cohRho, cohDen]; ring]; ring

/-- Repaired geometric dataset mixed `\ell_{2,1}` error bound (`LISTA.tex:860`, Erratum 3) under
`ListaGscpGoodParameters`, replacing `(s + 1)` with `2 * s`. -/
theorem supListaGscpL21Err_le_geom (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ k ≤
      (2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence) ^ k *
        ((s : ℝ) * β) + ((2 * (s : ℝ) * weightSeqL21Sup W) /
          (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (s : ℝ))) * σ :=
  supListaGscpL21Err_le_geom_aux (m := 2 * (s : ℝ)) hβ hσ (weightSeqL21Sup_nonneg W) (by positivity)
    hs_pos hμ_pos hs_upper (supListaGscpL21Err_succ_le hβ hσ hs_pos hgood) k

/-- Column-norm geometric dataset mixed `\ell_{2,1}` error bound (`LISTA.tex:860`,
`ListaGscpGoodParametersCol`), preserving `(s + 1)` via `weightSeqColL21Sup W`. -/
theorem supListaGscpL21Err_le_geom_col (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgood : ListaGscpGoodParametersCol (r := r) S β s σ W theta) (k : ℕ) :
    supListaGscpL21Err (r := r) S W theta β s σ k ≤
      (2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence) ^ k *
        ((s : ℝ) * β) + ((((s : ℝ) + 1) * weightSeqColL21Sup W) /
          (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (s : ℝ))) * σ :=
  supListaGscpL21Err_le_geom_aux (m := (s : ℝ) + 1) hβ hσ (weightSeqColL21Sup_nonneg W)
    (by positivity) hs_pos hμ_pos hs_upper (supListaGscpL21Err_succ_le_aux (a := 1) hβ hσ
      (weightSeqColL21Sup_nonneg W) hs_pos hgood.theta_eq fun j _ _ hmem ↦ by
      simpa using rowL2L1Norm_listaGSCPIter_succ_le_col hβ hgood hmem j) k

private lemma thm_convergence1_aux {m CW CW_max C : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hm : 0 < m)
    (hs_pos : 1 ≤ s) (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hC_eq : C = (m * CW_max) / cohDen S s) (hCW_pos : 0 < CW_max) (hCW_le : CW ≤ CW_max)
    (hgeom : ∀ k, supListaGscpL21Err (r := r) S W theta β s σ k ≤
      cohRho S s ^ k * ((s : ℝ) * β) + ((m * CW) / cohDen S s) * σ) :
    0 < listaGscpRateConst S s ∧ 0 < C ∧
    ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
      ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1‖ ≤
        (s : ℝ) * β * Real.exp (-listaGscpRateConst S s * (k : ℝ)) + C * σ := by
  obtain ⟨hρ0, hρ1, hden⟩ := rate_bounds_of_sparsity hs_pos hμ_pos hs_upper
  have hden' : 0 < cohDen S s := hden
  refine ⟨neg_pos.mpr (Real.log_neg hρ0 hρ1), by rw [hC_eq]; positivity, fun k pair hmem ↦ ?_⟩
  have hexp : cohRho S s ^ k = Real.exp (-listaGscpRateConst S s * (k : ℝ)) := by
    rw [listaGscpRateConst, neg_neg, mul_comm _ (k : ℝ), Real.exp_nat_mul, Real.exp_log hρ0]
  have hnoise : ((m * CW) / cohDen S s) * σ ≤ C * σ := by rw [hC_eq]; gcongr
  refine ((frobenius_norm_le_rowL2L1Norm _).trans
    ((rowL2L1Norm_le_supListaGscpL21Err (r := r) S W theta hβ k hmem).trans (hgeom k))).trans ?_
  rw [hexp, mul_comm _ ((s : ℝ) * β)]; gcongr

private lemma good_weight_bound_pos (hμ_pos : 0 < S.generalizedMutualCoherence) :
    0 < (Fintype.card p : ℝ) * Real.sqrt (Fintype.card q) * minGoodWeightMaxNorm S ∧
    0 < (Fintype.card q : ℝ) * Real.sqrt (Fintype.card p) * minGoodWeightMaxNorm S := by
  obtain ⟨hq, hnz⟩ := nonempty_and_colEuclidean_ne_zero_of_generalizedMutualCoherence_pos hμ_pos
  have _ : Nonempty p := by
    obtain ⟨j₀⟩ := hq; by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hnz j₀ (Subsingleton.elim _ _)
  have hp : 0 < (Fintype.card p : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqc : 0 < (Fintype.card q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm := minGoodWeightMaxNorm_pos hnz
  exact ⟨mul_pos (mul_pos hp (Real.sqrt_pos.mpr hqc)) hm,
    mul_pos (mul_pos hqc (Real.sqrt_pos.mpr hp)) hm⟩

/-- **Theorem 2** (`thm:convergence1`, lines 664–671): linear convergence rate of LISTA-GSCP on
`signalNoiseClass β s σ` under `ListaGscpGoodParameters`. -/
theorem thm_convergence1 (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgood : ListaGscpGoodParameters (r := r) S β s σ W theta) :
    0 < listaGscpRateConst S s ∧ 0 < listaGscpNoiseConst S s ∧
    ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
      ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1‖ ≤
        (s : ℝ) * β * Real.exp (-listaGscpRateConst S s * (k : ℝ)) +
          listaGscpNoiseConst S s * σ :=
  thm_convergence1_aux hβ hσ (by positivity) hs_pos hμ_pos hs_upper rfl
    (good_weight_bound_pos hμ_pos).1 (weightSeqL21Sup_le_of_goodWeightSet hgood.goodWeight)
    (supListaGscpL21Err_le_geom hβ hσ hs_pos hμ_pos hs_upper hgood)

/-- Column-norm variant of Theorem 2 (`thm:convergence1`) under `ListaGscpGoodParametersCol`. -/
theorem thm_convergence1_col (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgood : ListaGscpGoodParametersCol (r := r) S β s σ W theta) :
    0 < listaGscpRateConst S s ∧ 0 < listaGscpColNoiseConst S s ∧
    ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
      ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1‖ ≤
        (s : ℝ) * β * Real.exp (-listaGscpRateConst S s * (k : ℝ)) +
          listaGscpColNoiseConst S s * σ :=
  thm_convergence1_aux hβ hσ (by positivity) hs_pos hμ_pos hs_upper rfl
    (good_weight_bound_pos hμ_pos).2 (weightSeqColL21Sup_le_of_goodWeightSet hgood.goodWeight)
    (supListaGscpL21Err_le_geom_col hβ hσ hs_pos hμ_pos hs_upper hgood)

/-- End-to-end existence form of Theorem 2 (`thm:convergence1`) without passing `(W, theta)`. -/
theorem exists_listaGscp_convergence (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2) :
    0 < listaGscpRateConst S s ∧ 0 < listaGscpNoiseConst S s ∧
    ∃ (W : ℕ → Matrix p q ℝ) (theta : ℕ → ℝ), ListaGscpGoodParameters (r := r) S β s σ W theta ∧
      ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s σ,
        ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1‖ ≤
          (s : ℝ) * β * Real.exp (-listaGscpRateConst S s * (k : ℝ)) +
            listaGscpNoiseConst S s * σ := by
  obtain ⟨_, hnz⟩ := nonempty_and_colEuclidean_ne_zero_of_generalizedMutualCoherence_pos hμ_pos
  obtain ⟨W, theta, hgood⟩ := exists_listaGscpGoodParameters (r := r) hnz β s σ
  obtain ⟨hc, hC, hconv⟩ := thm_convergence1 hβ hσ hs_pos hμ_pos hs_upper hgood
  exact ⟨hc, hC, W, theta, hgood, hconv⟩

/-- Noiseless (`σ = 0`) reduction of Theorem 2 (`LISTA.tex` lines 674–677). -/
theorem thm_convergence1_noiseless (hβ : 0 ≤ β) (hs_pos : 1 ≤ s)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgood : ListaGscpGoodParameters (r := r) S β s 0 W theta) :
    0 < listaGscpRateConst S s ∧
    ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s 0,
      ‖listaGSCPIter S W theta (S * pair.1 + pair.2) 0 k - pair.1‖ ≤
        (s : ℝ) * β * Real.exp (-listaGscpRateConst S s * (k : ℝ)) := by
  obtain ⟨hc, _, hconv⟩ := thm_convergence1 hβ le_rfl hs_pos hμ_pos hs_upper hgood
  exact ⟨hc, fun k pair hmem ↦ by simpa using hconv k pair hmem⟩

/-- Intended-domain joint non-vacuity witness for Theorem 2 (`thm:convergence1`) on the
overcomplete `Fin 2 × Fin 3` column-normalized dictionary `overcompleteNormalizedDict`
(`μ̃ = 5/7`), with `β = 2`, `s = 1 < 6/5`, `σ = 1/10`, and a nonzero noisy sample
`(Xnat, Z) ∈ signalNoiseClass 2 1 (1/10)`. -/
theorem thm_convergence1_nonvacuous :
    overcompleteNormalizedDict ∈ Matrix.unitColNormSet (Fin 2) (Fin 3) ∧
    0 < overcompleteNormalizedDict.generalizedMutualCoherence ∧
    ((1 : ℕ) : ℝ) < (1 + 1 / overcompleteNormalizedDict.generalizedMutualCoherence) / 2 ∧
    (∃ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 (1 / 10),
      pair.1 ≠ 0 ∧ pair.2 ≠ 0) ∧
    (0 < listaGscpRateConst overcompleteNormalizedDict 1 ∧
      0 < listaGscpNoiseConst overcompleteNormalizedDict 1 ∧
      ∃ (W : ℕ → Matrix (Fin 2) (Fin 3) ℝ) (theta : ℕ → ℝ),
        ListaGscpGoodParameters (r := Fin 2) overcompleteNormalizedDict 2 1 (1 / 10) W theta ∧
        ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 (1 / 10),
          ‖listaGSCPIter overcompleteNormalizedDict W theta
              (overcompleteNormalizedDict * pair.1 + pair.2) 0 k - pair.1‖ ≤
            (1 : ℝ) * 2 * Real.exp (-listaGscpRateConst overcompleteNormalizedDict 1 * (k : ℝ)) +
              listaGscpNoiseConst overcompleteNormalizedDict 1 * (1 / 10)) := by
  have hS := overcompleteNormalizedDict_mem_unitColNormSet
  have hμ_eq : overcompleteNormalizedDict.generalizedMutualCoherence = 5 / 7 :=
    overcompleteNormalizedDict_generalizedMutualCoherence
  have hμ_pos : 0 < overcompleteNormalizedDict.generalizedMutualCoherence := by
    rw [hμ_eq]; norm_num
  have hs_upper :
      ((1 : ℕ) : ℝ) < (1 + 1 / overcompleteNormalizedDict.generalizedMutualCoherence) / 2 := by
    rw [hμ_eq]; norm_num
  let Xnat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun
    | 0, 0 => 2 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun
    | 0, 0 => 1 / 10 | 0, 1 => 0
    | 1, 0 => 0      | 1, 1 => 0
  have hmem : (Xnat, Z) ∈ signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 (1 / 10) := by
    rw [mem_signalNoiseClass_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;>
        rw [← sq_le_sq₀ (Matrix.rowL2Norm_nonneg _ _) (by norm_num), Matrix.rowL2Norm_sq] <;>
        simp [Xnat, Fin.sum_univ_two]
    · have hsub : Xnat.nonzeroRowFinset ⊆ ({0} : Finset (Fin 3)) := by
        intro i hi
        rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
        fin_cases i
        · exact Finset.mem_singleton_self 0
        · exact absurd (by ext j; fin_cases j <;> simp [Xnat]) hi
        · exact absurd (by ext j; fin_cases j <;> simp [Xnat]) hi
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [← sq_le_sq₀ (norm_nonneg Z) (by norm_num), frobenius_norm_sq_eq_sum_rowL2Norm_sq]
      simp_rw [Matrix.rowL2Norm_sq, Fin.sum_univ_two]
      simp [Z]
  have hXne : Xnat ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    simp [Xnat] at h
  have hZne : Z ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    simp [Z] at h
  exact ⟨hS, hμ_pos, hs_upper, ⟨(Xnat, Z), hmem, hXne, hZne⟩, by
    simpa using exists_listaGscp_convergence (p := Fin 2) (q := Fin 3) (r := Fin 2)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 10) le_rfl hμ_pos hs_upper⟩

end WholeDatasetAndTheorem2

section Erratum3Counterexample

private noncomputable def e3R0 : ℝ := (Real.sqrt 20)⁻¹

private lemma e3R0_pos : 0 < e3R0 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

private lemma e3R0_sq : e3R0 ^ 2 = 1 / 20 := by
  simp only [e3R0, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20)]; norm_num

private noncomputable def e3S1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![240 / 14401, 240 / 14401; 14399 / 14401, -(14399 / 14401)]

private noncomputable def e3S2 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 4 * e3R0 else -e3R0

private noncomputable def e3S : Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks e3S1 0 0 e3S2

private noncomputable def e3W1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![14401 / 640, 14401 / 640; 72005 / 115192, -(72005 / 115192)]

private noncomputable def e3W : Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks e3W1 0 0 e3S2

private lemma e3S2_transpose : e3S2ᵀ = e3S2 := by ext i j; simp [e3S2, eq_comm]

private lemma e3S2_row_sum (i : Fin 5) : ∑ j : Fin 5, e3S2 i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, e3S2 i j = ∑ _j ∈ Finset.univ.erase i, (-e3R0) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [e3S2, (Finset.ne_of_mem_erase hj).symm]
  rw [hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [e3S2, Matrix.of_apply, ite_true]
  ring

private lemma e3S2_mul_S2 (i j : Fin 5) :
    (e3S2ᵀ * e3S2) i j = if i = j then 1 else -(1 / 4) := by
  rw [Matrix.mul_apply, e3S2_transpose]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : e3S2 i i * e3S2 i i = 16 * e3R0 ^ 2 := by simp [e3S2]; ring
    have hoff : ∑ k ∈ Finset.univ.erase i, e3S2 i k * e3S2 k i =
        ∑ _k ∈ Finset.univ.erase i, e3R0 ^ 2 := Finset.sum_congr rfl fun k hk ↦ by
      have hki := Finset.ne_of_mem_erase hk
      simp [e3S2, hki, hki.symm, sq]
    have hcard : (Finset.univ.erase i).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hdiag, hoff, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
    nlinarith [e3R0_sq]
  · simp only [hij, ite_false]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hi : e3S2 i i * e3S2 i j = -(4 * e3R0 ^ 2) := by simp [e3S2, hij]; ring
    have hj : e3S2 i j * e3S2 j j = -(4 * e3R0 ^ 2) := by simp [e3S2, hij]; ring
    have hoff : ∑ k ∈ (Finset.univ.erase i).erase j, e3S2 i k * e3S2 k j =
        ∑ _k ∈ (Finset.univ.erase i).erase j, e3R0 ^ 2 := Finset.sum_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
      simp [e3S2, hki.symm, hkj, sq]
    have hcard : ((Finset.univ.erase i).erase j).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hi, hj, hoff, Finset.sum_const, hcard, nsmul_eq_mul]
    nlinarith [e3R0_sq]

private lemma e3W1_mul_S1 (i j : Fin 2) :
    (e3W1ᵀ * e3S1) i j = if i = j then 1 else -(1 / 4) := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e3W1, e3S1] <;> norm_num

private lemma e3W_transpose_mul_S :
    e3Wᵀ * e3S = Matrix.fromBlocks (e3W1ᵀ * e3S1) 0 0 (e3S2ᵀ * e3S2) := by
  rw [e3W, e3S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp

private lemma e3S_mem_unitColNormSet :
    e3S ∈ Matrix.unitColNormSet (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) := by
  rw [Matrix.mem_unitColNormSet_iff]
  rintro (j | j)
  · simp only [Fintype.sum_sum_type, e3S, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
    fin_cases j <;> norm_num [e3S1]
  · have hcol := e3S2_mul_S2 j j
    simp only [ite_true, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hcol
    simpa [Fintype.sum_sum_type, e3S] using hcol

private lemma e3S_coherence_and_goodWeight :
    e3S.generalizedMutualCoherence = 1 / 4 ∧ e3W ∈ goodWeightSet e3S := by
  have hW_adm : e3S.IsUnitDiagQuasiInverse e3Wᵀ := by
    rintro (i | i) <;> simp [e3W_transpose_mul_S, e3W1_mul_S1, e3S2_mul_S2]
  have hW_off : (e3Wᵀ * e3S).offDiagMax ≤ 1 / 4 := by
    rw [Matrix.offDiagMax_le_iff _ (by norm_num)]
    rintro (i | i) (j | j) hij
    · have hij' : i ≠ j := fun h ↦ hij (congrArg Sum.inl h)
      simp [e3W_transpose_mul_S, e3W1_mul_S1, hij']
    · simp [e3W_transpose_mul_S]
    · simp [e3W_transpose_mul_S]
    · have hij' : i ≠ j := fun h ↦ hij (congrArg Sum.inr h)
      simp [e3W_transpose_mul_S, e3S2_mul_S2, hij']
  have hμ : e3S.generalizedMutualCoherence = 1 / 4 := by
    refine le_antisymm ((Matrix.generalizedMutualCoherence_le_offDiagMax hW_adm).trans hW_off) ?_
    rw [Matrix.generalizedMutualCoherence_def]
    refine le_csInf ⟨_, ⟨e3Wᵀ, hW_adm, rfl⟩⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    have hrow_sum : ∑ j : Fin 5, (V * e3S) (Sum.inr 0) (Sum.inr j) = 0 := by
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.mul_sum]
      rcases r with r | r
      · simp [e3S]
      · simp [e3S, e3S2_row_sum]
    have hsplit := hrow_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5)), hV (Sum.inr 0)] at hsplit
    have habs : (1 : ℝ) ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 5),
        |(V * e3S) (Sum.inr 0) (Sum.inr j)| := by
      have h1 : (1 : ℝ) = |∑ j ∈ Finset.univ.erase (0 : Fin 5),
          (V * e3S) (Sum.inr 0) (Sum.inr j)| := by
        rw [show ∑ j ∈ Finset.univ.erase (0 : Fin 5), (V * e3S) (Sum.inr 0) (Sum.inr j) = -1 by
          linarith]; norm_num
      exact h1 ▸ Finset.abs_sum_le_sum_abs _ _
    have hle : ∑ j ∈ Finset.univ.erase (0 : Fin 5), |(V * e3S) (Sum.inr 0) (Sum.inr j)| ≤
        4 * (V * e3S).offDiagMax := by
      refine (Finset.sum_le_sum fun j hj ↦ Matrix.abs_apply_le_offDiagMax (V * e3S) ?_).trans ?_
      · exact fun h ↦ Finset.ne_of_mem_erase hj (Sum.inr.inj h).symm
      · simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 5)), nsmul_eq_mul]
    linarith
  have hW_opt : e3Wᵀ ∈ e3S.optimalCoherenceWeights :=
    ⟨hW_adm, le_antisymm (hW_off.trans hμ.symm.le)
      (hμ ▸ Matrix.generalizedMutualCoherence_le_offDiagMax hW_adm)⟩
  have h4r0 : 4 * e3R0 ≤ 14401 / 640 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [e3R0_sq]
  have hW_max : e3W.entryMaxNorm = 14401 / 640 := by
    refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨by norm_num, ?_⟩) ?_
    · rintro (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [e3W, e3W1] <;> norm_num
      · simp [e3W]; norm_num
      · simp [e3W]; norm_num
      · simp only [e3W, Matrix.fromBlocks_apply₂₂, e3S2, Matrix.of_apply]
        split_ifs
        · rw [abs_of_pos (mul_pos (by norm_num) e3R0_pos)]; exact h4r0
        · rw [abs_neg, abs_of_pos e3R0_pos]; linarith [e3R0_pos]
    · calc (14401 / 640 : ℝ) = |e3W (Sum.inl 0) (Sum.inl 0)| := by simp [e3W, e3W1]; norm_num
        _ ≤ e3W.entryMaxNorm := Matrix.abs_entry_le_entryMaxNorm e3W _ _
  refine ⟨hμ, ?_⟩
  rw [mem_goodWeightSet_iff]
  refine ⟨hW_opt, fun W' hW' ↦ ?_⟩
  have h00 : (W'ᵀ * e3S) (Sum.inl 0) (Sum.inl 0) = 1 := hW'.1 (Sum.inl 0)
  have h01 : |(W'ᵀ * e3S) (Sum.inl 0) (Sum.inl 1)| ≤ 1 / 4 := by
    rw [← hμ, ← hW'.2]
    exact Matrix.abs_apply_le_offDiagMax _ (by decide)
  have hadd : (W'ᵀ * e3S) (Sum.inl 0) (Sum.inl 0) + (W'ᵀ * e3S) (Sum.inl 0) (Sum.inl 1) =
      2 * (240 / 14401) * W' (Sum.inl 0) (Sum.inl 0) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      e3S, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, e3S1, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hge : 14401 / 640 ≤ W' (Sum.inl 0) (Sum.inl 0) := by linarith [(abs_le.mp h01).1]
  rw [hW_max]
  exact hge.trans ((le_abs_self _).trans (Matrix.abs_entry_le_entryMaxNorm W' _ _))

private lemma e3W_rowL2L1Norm_lt : e3W.rowL2L1Norm < 40 := by
  rw [Matrix.rowL2L1Norm_def, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hr0 : e3W.rowL2Norm (Sum.inl 0) < 34 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Matrix.rowL2Norm_sq, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [e3W, e3W1]; norm_num
  have hr1 : e3W.rowL2Norm (Sum.inl 1) < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Matrix.rowL2Norm_sq, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [e3W, e3W1]; norm_num
  have hrinr (i : Fin 5) : e3W.rowL2Norm (Sum.inr i) = 1 := by
    refine (sq_eq_sq₀ (Matrix.rowL2Norm_nonneg _ _) zero_le_one).mp ?_
    have hmul := e3S2_mul_S2 i i
    simp only [ite_true, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hmul
    have hsym (j : Fin 5) : e3S2 i j = e3S2 j i := by simp [e3S2, eq_comm]
    simpa [Matrix.rowL2Norm_sq, Fintype.sum_sum_type, e3W, hsym] using hmul
  have hsum : ∑ i : Fin 5, e3W.rowL2Norm (Sum.inr i) = 5 := by simp [hrinr]
  linarith

private noncomputable def e3Xnat : Matrix (Fin 2 ⊕ Fin 5) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ match r with | Sum.inl _ => 2000 | Sum.inr _ => 0

private noncomputable def e3Z : Matrix (Fin 2 ⊕ Fin 5) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = Sum.inl 0 then -1 else 0

private noncomputable def e3State (e : ℝ) : Matrix (Fin 2 ⊕ Fin 5) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ match r with | Sum.inl _ => 2000 - e | Sum.inr _ => 0

private noncomputable def e3ErrSeq (theta : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2000
  | k + 1 => (1 / 4) * e3ErrSeq theta k + (14401 / 640) + theta k

private lemma e3_iter_eq (theta : ℕ → ℝ) (hth : ∀ k, 0 ≤ theta k ∧ theta k ≤ 1200) (k : ℕ) :
    0 < e3ErrSeq theta k ∧ e3ErrSeq theta k ≤ 2000 ∧
      listaGSCPIter e3S (fun _ ↦ e3W) theta (e3S * e3Xnat + e3Z) 0 k =
        e3State (e3ErrSeq theta k) := by
  induction k with
  | zero =>
    refine ⟨by norm_num [e3ErrSeq], by norm_num [e3ErrSeq], ?_⟩
    ext (i | i) j <;> simp [listaGSCPIter_zero, e3State, e3ErrSeq]
  | succ k ih =>
    rcases ih with ⟨he0, he2000, hXk⟩
    have hθ0 := (hth k).1
    have hθ1200 := (hth k).2
    let e := e3ErrSeq theta k
    set Q := e3State e + e3Wᵀ * (e3S * e3Xnat + e3Z - e3S * e3State e)
    have hQ : ∀ r, Q r 0 = match r with
        | Sum.inl _ => 2000 - (1 / 4) * e - (14401 / 640)
        | Sum.inr _ => 0 := by
      have hmat : Q = e3State e - (e3Wᵀ * e3S) * (e3State e - e3Xnat) + e3Wᵀ * e3Z := by
        dsimp only [Q]
        rw [show e3S * e3Xnat + e3Z - e3S * e3State e = e3Z - e3S * (e3State e - e3Xnat) by
          rw [Matrix.mul_sub]; abel, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      intro r
      rw [hmat]
      have hWZ : (e3Wᵀ * e3Z) r 0 =
          match r with | Sum.inl _ => -(14401 / 640) | Sum.inr _ => 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
        · rcases r with r | r <;>
            [fin_cases r <;> simp [e3W, e3W1, e3Z]; simp [e3W, e3Z]]
        · intro b _ hb
          have hbz : e3Z b 0 = 0 := by simp [e3Z, hb]
          simp [hbz]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hWSX : ((e3Wᵀ * e3S) * (e3State e - e3Xnat)) r 0 =
          match r with | Sum.inl _ => -(3 / 4) * e | Sum.inr _ => 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hinr : ∑ j : Fin 5, (e3Wᵀ * e3S) r (Sum.inr j) *
            (e3State e - e3Xnat) (Sum.inr j) 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [e3State, e3Xnat]
        rw [hinr, add_zero]
        rcases r with r | r
        · fin_cases r <;>
            simp [e3W_transpose_mul_S, e3W1_mul_S1, e3State, e3Xnat] <;> ring
        · simp [e3W_transpose_mul_S]
      rcases r with r | r
      · rw [Matrix.add_apply, Matrix.sub_apply, hWZ, hWSX]; simp [e3State]; ring
      · rw [Matrix.add_apply, Matrix.sub_apply, hWZ, hWSX]; simp [e3State]
    have hQpos : theta k < 2000 - (1 / 4) * e - (14401 / 640) := by linarith
    have hmsto : msto (theta k) Q = e3State (e3ErrSeq theta (k + 1)) := by
      ext r j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases r with r | r
      · have hnorm : Q.rowL2Norm (Sum.inl r) = 2000 - (1 / 4) * e - (14401 / 640) := by
          rw [← sq_eq_sq₀ (Matrix.rowL2Norm_nonneg _ _) (by linarith), Matrix.rowL2Norm_sq,
            Fin.sum_univ_one, hQ (Sum.inl r), sq]
        have hlt : theta k < Q.rowL2Norm (Sum.inl r) := hnorm ▸ hQpos
        have hrow := msto_row_eq_of_lt Q (hθ0.trans_lt hlt) hlt (i := Sum.inl r)
        have hentry := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hrow
        simp only [PaperLib.Matrix.rowVec_apply, PiLp.smul_apply, smul_eq_mul] at hentry
        rw [hentry, hnorm, hQ (Sum.inl r)]
        have hnz : 2000 - (1 / 4) * e - (14401 / 640) ≠ 0 := by linarith
        change _ = 2000 - e3ErrSeq theta (k + 1)
        rw [e3ErrSeq, sub_mul, one_mul, div_mul_cancel₀ _ hnz]
        dsimp only [e]
        ring
      · have hQ0 : Q (Sum.inr r) = 0 := by
          ext c; obtain rfl : c = 0 := Subsingleton.elim c 0; exact hQ (Sum.inr r)
        have hle : Q.rowL2Norm (Sum.inr r) ≤ theta k := by
          rw [(Matrix.rowL2Norm_eq_zero_iff Q _).mpr hQ0]; exact hθ0
        rw [msto_row_eq_zero_of_le Q hle]
        simp [e3State]
    refine ⟨by rw [e3ErrSeq]; linarith, by rw [e3ErrSeq]; linarith, ?_⟩
    rw [listaGSCPIter_succ, hXk]
    exact hmsto

/-- Concrete counterexample for Erratum 3 (`LISTA.tex` lines 834, 846–847, 860, 863, 865):
for a column-normalized `(Fin 2 ⊕ Fin 5) × (Fin 2 ⊕ Fin 5)` block dictionary `S` with
`S.generalizedMutualCoherence = 1 / 4`, sparsity `s = 2 < (1 + 1 / μ̃) / 2`, `β = 2000`, `σ = 1`,
valid `ListaGscpGoodParameters (r := Fin 1) S 2000 2 1 W theta` (`C_W = weightSeqL21Sup W < 40`),
and `(Xnat, Z) ∈ signalNoiseClass 2000 2 1` (`Xnat.nonzeroRowFinset.card = 2`), the literal
paper `+ σ * C_W` and `(s + 1) * C_W` formulas fail simultaneously at `k = 0` and at
`k + 1 = 31`. -/
theorem erratum3_mid2_and_noise_const_counterexample :
    ∃ (S : Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℝ)
      (W : ℕ → Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℝ) (theta : ℕ → ℝ)
      (Xnat Z : Matrix (Fin 2 ⊕ Fin 5) (Fin 1) ℝ),
      S ∈ Matrix.unitColNormSet (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ∧
      0 < S.generalizedMutualCoherence ∧
      ((2 : ℕ) : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2 ∧
      ListaGscpGoodParameters (r := Fin 1) S 2000 2 1 W theta ∧
      (Xnat, Z) ∈ signalNoiseClass (p := Fin 2 ⊕ Fin 5) (q := Fin 2 ⊕ Fin 5) (r := Fin 1)
        2000 2 1 ∧
      Xnat.nonzeroRowFinset.card = 2 ∧
      S.generalizedMutualCoherence * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) *
          (listaGSCPIter S W theta (S * Xnat + Z) 0 0 - Xnat).rowL2L1Norm +
          (Xnat.nonzeroRowFinset.card : ℝ) * theta 0 + 1 * weightSeqL21Sup W <
        (listaGSCPIter S W theta (S * Xnat + Z) 0 1 - Xnat).rowL2L1Norm ∧
      ((2 : ℝ) - 1) * S.generalizedMutualCoherence *
          supListaGscpL21Err (r := Fin 1) S W theta 2000 2 1 0 +
          (2 : ℝ) * theta 0 + 1 * weightSeqL21Sup W <
        supListaGscpL21Err (r := Fin 1) S W theta 2000 2 1 1 ∧
      ∃ k : ℕ,
        ((2 * S.generalizedMutualCoherence * (2 : ℝ) - S.generalizedMutualCoherence) ^ (k + 1) *
            ((2 : ℝ) * 2000) +
          ((((2 : ℝ) + 1) * weightSeqL21Sup W) /
            (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (2 : ℝ))) *
            1 <
          supListaGscpL21Err (r := Fin 1) S W theta 2000 2 1 (k + 1)) ∧
        ((2 : ℝ) * 2000 * Real.exp (-listaGscpRateConst S 2 * ((k + 1 : ℕ) : ℝ)) +
          ((((2 : ℝ) + 1) * weightSeqL21Sup W) /
            (1 + S.generalizedMutualCoherence - 2 * S.generalizedMutualCoherence * (2 : ℝ))) *
            1 <
          supListaGscpL21Err (r := Fin 1) S W theta 2000 2 1 (k + 1)) := by
  obtain ⟨hμ, hW⟩ := e3S_coherence_and_goodWeight
  have hμ_pos : 0 < e3S.generalizedMutualCoherence := by rw [hμ]; norm_num
  have hs_up : ((2 : ℕ) : ℝ) < (1 + 1 / e3S.generalizedMutualCoherence) / 2 := by
    rw [hμ]; norm_num
  let Wseq : ℕ → Matrix (Fin 2 ⊕ Fin 5) (Fin 2 ⊕ Fin 5) ℝ := fun _ ↦ e3W
  let theta := goodListaGscpTheta (r := Fin 1) e3S Wseq 2000 2 1
  have hgood : ListaGscpGoodParameters (r := Fin 1) e3S 2000 2 1 Wseq theta := by
    rw [listaGscpGoodParameters_iff]
    exact ⟨fun _ ↦ hW, goodListaGscpTheta_eq e3S Wseq 2000 2 1⟩
  have hCW_eq : weightSeqL21Sup Wseq = e3W.rowL2L1Norm := by
    rw [weightSeqL21Sup_def]
    dsimp only [Wseq]
    rw [Set.range_const, csSup_singleton]
  have hCW0 : 0 ≤ weightSeqL21Sup Wseq := weightSeqL21Sup_nonneg Wseq
  have hCW_lt : weightSeqL21Sup Wseq < 40 := hCW_eq ▸ e3W_rowL2L1Norm_lt
  have hmem : (e3Xnat, e3Z) ∈ signalNoiseClass
      (p := Fin 2 ⊕ Fin 5) (q := Fin 2 ⊕ Fin 5) (r := Fin 1) 2000 2 1 := by
    rw [mem_signalNoiseClass_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · rcases i with i | i
      · rw [← sq_le_sq₀ (Matrix.rowL2Norm_nonneg _ _) (by norm_num), Matrix.rowL2Norm_sq,
          Fin.sum_univ_one]
        simp [e3Xnat]
      · rw [← sq_le_sq₀ (Matrix.rowL2Norm_nonneg _ _) (by norm_num), Matrix.rowL2Norm_sq,
          Fin.sum_univ_one]
        simp [e3Xnat]
    · have hsub : e3Xnat.nonzeroRowFinset ⊆ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 5)) := by
        rintro (i | i) hi
        · fin_cases i <;> simp
        · exact absurd (by ext j; simp [e3Xnat])
            ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero _ _).mp hi)
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq_eq_sum_rowL2Norm_sq]
      simp_rw [Matrix.rowL2Norm_sq, Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [e3Z]
  have hcard : e3Xnat.nonzeroRowFinset.card = 2 := by
    have heq : e3Xnat.nonzeroRowFinset = ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 5)) := by
      ext (i | i)
      · fin_cases i <;> simp [e3Xnat]
      · simp [e3Xnat]
    rw [heq]; simp
  have htheta_b : ∀ k, 0 ≤ theta k ∧ theta k ≤ 1200 := fun k ↦ by
    have hsup_le := supListaGscpL21Err_le_geom (by norm_num : (0 : ℝ) ≤ 2000)
      (by norm_num : (0 : ℝ) ≤ 1) (by decide : 1 ≤ 2) hμ_pos hs_up hgood k
    have hpow : (2 * e3S.generalizedMutualCoherence * (2 : ℝ) -
        e3S.generalizedMutualCoherence) ^ k ≤ 1 := by
      rw [hμ]; norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
    have h4640 : supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 k ≤ 4640 := by
      have h1 : (2 * e3S.generalizedMutualCoherence * (2 : ℝ) -
          e3S.generalizedMutualCoherence) ^ k * ((2 : ℝ) * 2000) ≤ 4000 := by
        nlinarith [hpow]
      rw [hμ] at hsup_le h1
      norm_num at hsup_le h1
      linarith
    have hθk := hgood.theta_eq k
    rw [hμ] at hθk
    exact ⟨hθk ▸ add_nonneg (mul_nonneg (by norm_num) (supListaGscpL21Err_nonneg _ _ _ _ _ _ _))
      (mul_nonneg zero_le_one hCW0), by linarith⟩
  have herr_norm (k : ℕ) :
      (listaGSCPIter e3S Wseq theta (e3S * e3Xnat + e3Z) 0 k - e3Xnat).rowL2L1Norm =
        2 * e3ErrSeq theta k := by
    obtain ⟨he0, _, hXk⟩ := e3_iter_eq theta htheta_b k
    rw [hXk, Matrix.rowL2L1Norm_def, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hl0 : (e3State (e3ErrSeq theta k) - e3Xnat).rowL2Norm (Sum.inl 0) =
        e3ErrSeq theta k := by
      rw [← sq_eq_sq₀ (Matrix.rowL2Norm_nonneg _ _) he0.le, Matrix.rowL2Norm_sq, Fin.sum_univ_one]
      simp [e3State, e3Xnat]
    have hl1 : (e3State (e3ErrSeq theta k) - e3Xnat).rowL2Norm (Sum.inl 1) =
        e3ErrSeq theta k := by
      rw [← sq_eq_sq₀ (Matrix.rowL2Norm_nonneg _ _) he0.le, Matrix.rowL2Norm_sq, Fin.sum_univ_one]
      simp [e3State, e3Xnat]
    have hri (i : Fin 5) : (e3State (e3ErrSeq theta k) - e3Xnat).rowL2Norm (Sum.inr i) = 0 := by
      rw [Matrix.rowL2Norm_eq_zero_iff]; ext j; simp [e3State, e3Xnat]
    simp [hl0, hl1, hri]; ring
  have hsup0 : supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 0 = 4000 := by
    refine le_antisymm ((supListaGscpL21Err_zero_le (r := Fin 1) e3S Wseq theta
      (by norm_num : (0 : ℝ) ≤ 2000) (by norm_num : (0 : ℝ) ≤ 1) 2).trans_eq (by norm_num)) ?_
    have hle := rowL2L1Norm_le_supListaGscpL21Err e3S Wseq theta (by norm_num) 0 hmem
    rwa [herr_norm 0, e3ErrSeq, show (2 : ℝ) * 2000 = 4000 by norm_num] at hle
  have hmid2_fail :
      e3S.generalizedMutualCoherence * ((e3Xnat.nonzeroRowFinset.card : ℝ) - 1) *
          (listaGSCPIter e3S Wseq theta (e3S * e3Xnat + e3Z) 0 0 - e3Xnat).rowL2L1Norm +
          (e3Xnat.nonzeroRowFinset.card : ℝ) * theta 0 + 1 * weightSeqL21Sup Wseq <
        (listaGSCPIter e3S Wseq theta (e3S * e3Xnat + e3Z) 0 1 - e3Xnat).rowL2L1Norm := by
    rw [hcard, herr_norm 0, herr_norm 1, hμ]
    simp only [e3ErrSeq]
    norm_num
    linarith
  have h846_fail :
      ((2 : ℝ) - 1) * e3S.generalizedMutualCoherence *
          supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 0 +
          (2 : ℝ) * theta 0 + 1 * weightSeqL21Sup Wseq <
        supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 1 := by
    have hle1 := rowL2L1Norm_le_supListaGscpL21Err e3S Wseq theta (by norm_num) 1 hmem
    dsimp only at hle1
    rw [herr_norm 1] at hle1
    simp only [e3ErrSeq] at hle1
    rw [hsup0, hμ]
    norm_num at hle1 ⊢
    linarith
  have herr_lb (k : ℕ) : 4 * (14401 / 640 + weightSeqL21Sup Wseq) ≤ e3ErrSeq theta k := by
    induction k with
    | zero => rw [e3ErrSeq]; linarith
    | succ k ih =>
      have hsup_ge := rowL2L1Norm_le_supListaGscpL21Err e3S Wseq theta (by norm_num) k hmem
      rw [herr_norm k] at hsup_ge
      have hθk := hgood.theta_eq k
      rw [hμ] at hθk
      rw [e3ErrSeq, hθk]
      linarith
  have hexp31 : Real.exp (-listaGscpRateConst e3S 2 * ((30 + 1 : ℕ) : ℝ)) =
      (2 * e3S.generalizedMutualCoherence * (2 : ℝ) - e3S.generalizedMutualCoherence) ^
        (30 + 1) := by
    rw [listaGscpRateConst, neg_neg, mul_comm _ (((30 + 1 : ℕ) : ℝ)), Real.exp_nat_mul,
      Real.exp_log (by rw [hμ]; norm_num)]
    simp only [Nat.cast_ofNat]
  have h860_fail :
      (2 * e3S.generalizedMutualCoherence * (2 : ℝ) - e3S.generalizedMutualCoherence) ^ (30 + 1) *
          ((2 : ℝ) * 2000) +
        ((((2 : ℝ) + 1) * weightSeqL21Sup Wseq) /
          (1 + e3S.generalizedMutualCoherence - 2 * e3S.generalizedMutualCoherence * (2 : ℝ))) *
          1 <
        supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 (30 + 1) := by
    have hsup31 := rowL2L1Norm_le_supListaGscpL21Err e3S Wseq theta (by norm_num) 31 hmem
    rw [herr_norm 31] at hsup31
    have hlb31 := herr_lb 31
    rw [hμ]
    norm_num at *
    linarith
  have h865_fail :
      (2 : ℝ) * 2000 * Real.exp (-listaGscpRateConst e3S 2 * ((30 + 1 : ℕ) : ℝ)) +
        ((((2 : ℝ) + 1) * weightSeqL21Sup Wseq) /
          (1 + e3S.generalizedMutualCoherence - 2 * e3S.generalizedMutualCoherence * (2 : ℝ))) *
          1 <
        supListaGscpL21Err (r := Fin 1) e3S Wseq theta 2000 2 1 (30 + 1) := by
    rwa [hexp31, mul_comm ((2 : ℝ) * 2000)]
  exact ⟨e3S, Wseq, theta, e3Xnat, e3Z, e3S_mem_unitColNormSet, hμ_pos, hs_up, hgood, hmem,
    hcard, hmid2_fail, h846_fail, 30, h860_fail, h865_fail⟩

end Erratum3Counterexample

end Papers.arxiv_2106_10426
